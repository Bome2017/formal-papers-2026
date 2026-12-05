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

public import Papers.arxiv_2606_23162.TesterCommon
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Sublinear On-the-Fly Evaluator of `Ψ` (`evalPsiProg`, `evalPsiFn`)

Implements and verifies the deterministic `O(t * log n)` FS-RAM evaluator `evalPsiProg` of
`Ψ(x₁^{j₁}⋯xₜ^{jₜ}) = a₁^{j₁} * ⋯ * aₜ^{jₜ}` (`main.tex:349, 483`) used by Algorithm 2
(`TestersTwoSided.lean`), together with its pure magma-independent semantics `evalPsiFn` and
exact agreement with `evalHom` on every finite abelian group.

## Main definitions

* `evalPsiProg`, `evalPsiFn`.

## Main results

* `evalPsiProg_isDetFS`, `evalPsiProg_bounds`, `evalPsiProg_eq_evalPsiFn`,
  `evalPsiFn_eq_evalHom`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Self-Contained Binary-Exponentiation Step (`fsPowProg`) -/

private def fsPowStep : RAMStmt :=
  ramSeq
    [ .ite (.mod (.reg regPsiE) (.const 2))
        (.oracleMul regPsiTmp (.reg regPsiTmp) (.reg regPsiCur)) .skip,
      .assign regPsiE (.div (.reg regPsiE) (.const 2)),
      .ite (.lt (.const 0) (.reg regPsiE))
        (.oracleMul regPsiCur (.reg regPsiCur) (.reg regPsiCur)) .skip ]

private def fsPowProg (bits : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regPsiTmp (.reg regPsiAcc),
      .assign regPsiCur (.reg regPsiBase),
      .assign regPsiE (.reg regPsiExp),
      forUpProg regPsiPI regPsiPLim (.const bits) fsPowStep ]

private theorem fsPowProg_isDetFS (bits : ℕ) : (fsPowProg bits).IsDetFS :=
  ⟨trivial, trivial, trivial,
    forUpProg_isDetFS ⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩⟩

private theorem fsPowStep_execDetFS {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (u : RAMState) :
    let e := u.regs regPsiE
    let r1 := if e % 2 ≠ 0 then
        (op ⟨u.regs regPsiTmp % n, Nat.mod_lt _ (NeZero.pos n)⟩
            ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩).val
      else u.regs regPsiTmp
    let c1 := if 0 < e / 2 then
        (op ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩
            ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩).val
      else u.regs regPsiCur
    let res := fsPowStep.execDetFS op u
    res.1 = ((u.setReg regPsiTmp r1).setReg regPsiE (e / 2)).setReg regPsiCur c1 ∧
    res.2.1 ≤ 24 ∧ res.2.2 ≤ 2 := by
  dsimp only
  set e := u.regs regPsiE
  have h1 : ((RAMStmt.ite (.mod (.reg regPsiE) (.const 2))
      (.oracleMul regPsiTmp (.reg regPsiTmp) (.reg regPsiCur)) .skip).execDetFS op u).1 =
      (if e % 2 ≠ 0 then
        u.setReg regPsiTmp (op ⟨u.regs regPsiTmp % n, Nat.mod_lt _ (NeZero.pos n)⟩
          ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩).val
      else u) ∧
      ((RAMStmt.ite (.mod (.reg regPsiE) (.const 2))
        (.oracleMul regPsiTmp (.reg regPsiTmp) (.reg regPsiCur)) .skip).execDetFS op u).2.1 ≤ 8 ∧
      ((RAMStmt.ite (.mod (.reg regPsiE) (.const 2))
        (.oracleMul regPsiTmp (.reg regPsiTmp) (.reg regPsiCur)) .skip).execDetFS op u).2.2 ≤
        1 := by
    by_cases hodd : e % 2 ≠ 0
    · simp [e, hodd]
    · simp [e, hodd]
  have hst : (if e % 2 ≠ 0 then
        u.setReg regPsiTmp (op ⟨u.regs regPsiTmp % n, Nat.mod_lt _ (NeZero.pos n)⟩
          ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩).val
      else u) = u.setReg regPsiTmp (if e % 2 ≠ 0 then
        (op ⟨u.regs regPsiTmp % n, Nat.mod_lt _ (NeZero.pos n)⟩
          ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩).val
      else u.regs regPsiTmp) := by
    by_cases hodd : e % 2 ≠ 0
    · simp [hodd]
    · simp only [hodd, ↓reduceIte]
      ext r
      · by_cases hr : r = regPsiTmp
        · subst hr; simp
        · simp [RAMState.setReg_regs_ne _ hr]
      · simp
  set u1 := u.setReg regPsiTmp (if e % 2 ≠ 0 then
    (op ⟨u.regs regPsiTmp % n, Nat.mod_lt _ (NeZero.pos n)⟩
      ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩).val
    else u.regs regPsiTmp)
  set u2 := u1.setReg regPsiE (e / 2)
  have hu1E : u1.regs regPsiE = e := by simp [u1, e]
  have hu1C : u1.regs regPsiCur = u.regs regPsiCur := by simp [u1]
  have h2 : ((RAMStmt.ite (.lt (.const 0) (.reg regPsiE))
      (.oracleMul regPsiCur (.reg regPsiCur) (.reg regPsiCur)) .skip).execDetFS op u2).1 =
      u2.setReg regPsiCur (if 0 < e / 2 then
        (op ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩
          ⟨u.regs regPsiCur % n, Nat.mod_lt _ (NeZero.pos n)⟩).val
      else u.regs regPsiCur) ∧
      ((RAMStmt.ite (.lt (.const 0) (.reg regPsiE))
        (.oracleMul regPsiCur (.reg regPsiCur) (.reg regPsiCur)) .skip).execDetFS op u2).2.1 ≤ 8 ∧
      ((RAMStmt.ite (.lt (.const 0) (.reg regPsiE))
        (.oracleMul regPsiCur (.reg regPsiCur) (.reg regPsiCur)) .skip).execDetFS op u2).2.2 ≤
        1 := by
    have hu2E : u2.regs regPsiE = e / 2 := by simp [u2]
    have hu2C : u2.regs regPsiCur = u.regs regPsiCur := by simp [u2, hu1C]
    by_cases hpos : 0 < e / 2
    · simp [hu2E, hpos, hu2C]
    · simp only [execDetFS_skip, execDetFS_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt, hu2E, hpos,
        ↓reduceIte, ne_eq, not_true_eq_false]
      refine ⟨?_, by omega, by omega⟩
      ext r
      · by_cases hr : r = regPsiCur
        · subst hr; rw [RAMState.setReg_regs_same, hu2C]
        · rw [RAMState.setReg_regs_ne _ hr]
      · simp
  rcases hr1 : (RAMStmt.ite (.mod (.reg regPsiE) (.const 2))
      (.oracleMul regPsiTmp (.reg regPsiTmp) (.reg regPsiCur)) .skip).execDetFS op u with
    ⟨st1, c1, q1⟩
  rw [hr1] at h1; dsimp only at h1
  have hst1 : st1 = u1 := h1.1.trans hst
  subst hst1
  have hu1_assign : (RAMStmt.assign regPsiE (.div (.reg regPsiE) (.const 2))).execDetFS op u1 =
      (u2, 4, 0) := by
    simp [hu1E, u2]
  rcases hr2 : (RAMStmt.ite (.lt (.const 0) (.reg regPsiE))
      (.oracleMul regPsiCur (.reg regPsiCur) (.reg regPsiCur)) .skip).execDetFS op u2 with
    ⟨st2, c2, q2⟩
  rw [hr2] at h2; dsimp only at h2
  have hfull : fsPowStep.execDetFS op u = (st2, c1 + (4 + c2), q1 + (0 + q2)) := by
    have hSeq : ∀ a b st, (RAMStmt.seq a b).execDetFS op st =
        let x := a.execDetFS op st; let y := b.execDetFS op x.1
        (y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) := fun _ _ _ => rfl
    simp only [fsPowStep, ramSeq_cons_cons, ramSeq_singleton]
    rw [hSeq, hr1]; dsimp only
    rw [hSeq, hu1_assign]; dsimp only
    rw [hr2]
  rw [hfull]; dsimp only; exact ⟨h2.1, by omega, by omega⟩

private def fsPowPureStep {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (r, c, e) := st
  let r' := if e % 2 ≠ 0 then
    (op ⟨r % n, Nat.mod_lt _ (NeZero.pos n)⟩ ⟨c % n, Nat.mod_lt _ (NeZero.pos n)⟩).val else r
  let c' := if 0 < e / 2 then
    (op ⟨c % n, Nat.mod_lt _ (NeZero.pos n)⟩ ⟨c % n, Nat.mod_lt _ (NeZero.pos n)⟩).val else c
  (r', c', e / 2)

private theorem fsPowProg_spec_det {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (bits : ℕ) (s₀ : RAMState) :
    let res := (fsPowProg bits).execDetFS op s₀
    let fin := (fsPowPureStep op)^[bits]
      (s₀.regs regPsiAcc, s₀.regs regPsiBase, s₀.regs regPsiExp)
    res.1.regs regPsiTmp = fin.1 ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regPsiTmp → r ≠ regPsiCur → r ≠ regPsiE → r ≠ regPsiPI → r ≠ regPsiPLim →
      res.1.regs r = s₀.regs r) ∧
    res.2.1 ≤ 35 * bits + 20 ∧
    res.2.2 ≤ 2 * bits := by
  set s1 := ((s₀.setReg regPsiTmp (s₀.regs regPsiAcc)).setReg regPsiCur
    (s₀.regs regPsiBase)).setReg regPsiE (s₀.regs regPsiExp)
  let Inv (k : ℕ) (u : RAMState) : Prop :=
    (u.regs regPsiTmp, u.regs regPsiCur, u.regs regPsiE) =
      (fsPowPureStep op)^[k] (s₀.regs regPsiAcc, s₀.regs regPsiBase, s₀.regs regPsiExp) ∧
    u.arrs = s₀.arrs ∧
    (∀ r, r ≠ regPsiTmp → r ≠ regPsiCur → r ≠ regPsiE → r ≠ regPsiPI → r ≠ regPsiPLim →
      u.regs r = s₀.regs r)
  have hLoop := forUpProg_detFS_spec op (by decide : regPsiPI ≠ regPsiPLim) (.const bits) fsPowStep
    s1 Inv
    ⟨by simp [s1],
     by simp [s1],
     fun r h1 h2 h3 h4 h5 => by
       simp [s1, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
         RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h5]⟩
    (fun i u _ hI hL ⟨hTrip, hArr, hReg⟩ => by
      have hst := fsPowStep_execDetFS op u
      rw [hst.1]
      refine ⟨by simp [hI],
        by simp [hL],
        ⟨by
           rw [Function.iterate_succ_apply', ← hTrip]
           simp [fsPowPureStep],
         by simp [hArr],
         fun r h1 h2 h3 h4 h5 => by
           simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h2,
             RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h1]
           exact hReg r h1 h2 h3 h4 h5⟩⟩)
  have hStepDet : fsPowStep.IsDetFS := ⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩
  have hLoopCost :
      ((forUpProg regPsiPI regPsiPLim (.const bits) fsPowStep).execDetFS op s1).2.1 ≤
        1 + 6 + bits * (24 + 7) ∧
      ((forUpProg regPsiPI regPsiPLim (.const bits) fsPowStep).execDetFS op s1).2.2 ≤
        bits * 2 := by
    have hDet := forUpProg_detH_spec (fsHandleOracle op) (by decide : regPsiPI ≠ regPsiPLim)
      (.const bits) fsPowStep s1 () (fun _ _ _ => True) 24 2 trivial
      (fun _ u ω _ hI hL _ => by
        cases ω
        have hst := fsPowStep_execDetFS op u
        have heq := RAMStmt.execDetH_fsHandleOracle op hStepDet u
        dsimp only at heq hst
        refine ⟨by
            rw [show (fsPowStep.execDetH (fsHandleOracle op) u ()).1 =
              (fsPowStep.execDetFS op u).1 from congrArg Prod.fst heq, hst.1]
            simp [hI],
          by
            rw [show (fsPowStep.execDetH (fsHandleOracle op) u ()).1 =
              (fsPowStep.execDetFS op u).1 from congrArg Prod.fst heq, hst.1]
            simp [hL],
          trivial,
          by
            rw [show (fsPowStep.execDetH (fsHandleOracle op) u ()).2.2.1 =
              (fsPowStep.execDetFS op u).2.1 from congrArg (fun x => x.2.1) heq]
            exact hst.2.1,
          by
            rw [show (fsPowStep.execDetH (fsHandleOracle op) u ()).2.2.2 =
              (fsPowStep.execDetFS op u).2.2 from congrArg (fun x => x.2.2) heq]
            exact hst.2.2⟩)
    have hEqF := RAMStmt.execDetH_fsHandleOracle op
      (p := forUpProg regPsiPI regPsiPLim (.const bits) fsPowStep) (forUpProg_isDetFS hStepDet) s1
    dsimp only at hEqF hDet
    have h1 := hDet.2.2.2.1; have h2 := hDet.2.2.2.2
    simp only [RAMExpr.eval_const, RAMExpr.cost_const] at h1 h2
    rw [← congrArg (fun x => x.2.1) hEqF, ← congrArg (fun x => x.2.2) hEqF]
    exact ⟨h1, h2⟩
  have hfin : (fsPowProg bits).execDetFS op s₀ =
      let r := (forUpProg regPsiPI regPsiPLim (.const bits) fsPowStep).execDetFS op s1
      (r.1, 6 + r.2.1, r.2.2) := by
    simp only [fsPowProg, ramSeq_cons_cons, ramSeq_singleton, execDetFS_assign, execDetFS_seq,
      RAMExpr.eval_reg, RAMExpr.cost_reg,
      RAMState.setReg_regs_ne _ (by decide : regPsiBase ≠ regPsiTmp),
      RAMState.setReg_regs_ne _ (by decide : regPsiExp ≠ regPsiCur),
      RAMState.setReg_regs_ne _ (by decide : regPsiExp ≠ regPsiTmp), zero_add]
    rcases (forUpProg regPsiPI regPsiPLim (.const bits) fsPowStep).execDetFS op s1 with ⟨st, c, q⟩
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  rw [hfin]; dsimp only
  have hInvF : Inv bits
      ((forUpProg regPsiPI regPsiPLim (.const bits) fsPowStep).execDetFS op s1).1 := by
    simpa using hLoop.2.2
  exact ⟨congrArg Prod.fst hInvF.1, hInvF.2.1, hInvF.2.2, by omega, by omega⟩

private theorem fsPowPureStep_iter_group {n : ℕ} [NeZero n] (g : CommGroup (Fin n))
    (bits : ℕ) (acc a : OnGroup g) (e : ℕ) (hbits : e < 2 ^ bits) :
    ((fsPowPureStep g.mul)^[bits] ((onGroupEquiv g acc).val, (onGroupEquiv g a).val, e)).1 =
      (onGroupEquiv g (acc * a ^ e)).val := by
  induction bits generalizing acc a e with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hbits
    subst hbits; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [fsPowPureStep]
    have hm1 : (⟨(onGroupEquiv g acc).val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
        onGroupEquiv g acc := Fin.ext (Nat.mod_eq_of_lt (onGroupEquiv g acc).isLt)
    have hm2 : (⟨(onGroupEquiv g a).val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
        onGroupEquiv g a := Fin.ext (Nat.mod_eq_of_lt (onGroupEquiv g a).isLt)
    rw [hm1, hm2]
    have hmul : ∀ x y : OnGroup g, g.mul (onGroupEquiv g x) (onGroupEquiv g y) =
        onGroupEquiv g (x * y) := fun x y => by
      rw [onGroupEquiv_apply, onGroupEquiv_apply, onGroupEquiv_apply, onGroup_mul_val]
    rw [hmul, hmul]
    have hdiv : e / 2 < 2 ^ k := by rw [pow_succ'] at hbits; omega
    split_ifs with hodd hpos
    · rw [ih (acc * a) (a * a) (e / 2) hdiv]
      congr 2
      have he : e = 2 * (e / 2) + 1 := by omega
      calc (acc * a) * (a * a) ^ (e / 2)
          = acc * (a * (a ^ 2) ^ (e / 2)) := by rw [← sq, mul_assoc]
        _ = acc * a ^ (2 * (e / 2) + 1) := by rw [← pow_mul, ← pow_succ']
        _ = acc * a ^ e := by rw [← he]
    · have hd0 : e / 2 = 0 := by omega
      have he1 : e = 1 := by omega
      rw [hd0, he1, ih (acc * a) a 0 (by positivity)]
      simp
    · rw [ih acc (a * a) (e / 2) hdiv]
      congr 2
      have he : e = 2 * (e / 2) := by omega
      calc acc * (a * a) ^ (e / 2) = acc * (a ^ 2) ^ (e / 2) := by rw [sq]
        _ = acc * a ^ (2 * (e / 2)) := by rw [← pow_mul]
        _ = acc * a ^ e := by rw [← he]
    · have he0 : e = 0 := by omega
      rw [he0, show 0 / 2 = 0 from rfl, ih acc a 0 (by positivity)]

/-! ### Sublinear On-the-Fly Evaluator of `Ψ` (`evalPsiProg`, `evalPsiFn`) -/

private def evalPsiBody (n : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regPsiExp (.mod (.reg regPsiRem) (.load arrK (.reg regPsiI))),
      .assign regPsiRem (.div (.reg regPsiRem) (.load arrK (.reg regPsiI))),
      .assign regPsiBase (.load arrGen (.reg regPsiI)),
      fsPowProg (Nat.log 2 n + 1),
      .assign regPsiAcc (.reg regPsiTmp) ]

/-- Deterministic FS-RAM evaluator of `Ψ(code)` in `O(t * log n)` queries and RAM steps
(`main.tex:349, 483`): reads `code` from `regCode`, identity handle from `regTestId`, generators
from `arrGen`, radices from `arrK`, and writes `Ψ(code) % n` (`< n`) into `regDst`.
Uses scratch `167..178`. -/
def evalPsiProg (n regCode regDst : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regPsiAcc (.reg regTestId),
      .assign regPsiRem (.reg regCode),
      forUpProg regPsiI regPsiILim (.reg regT) (evalPsiBody n),
      .assign regDst (.mod (.reg regPsiAcc) (.const n)) ]

/-- `evalPsiProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem evalPsiProg_isDetFS (n regCode regDst : ℕ) : (evalPsiProg n regCode regDst).IsDetFS :=
  ⟨trivial, trivial,
    forUpProg_isDetFS ⟨trivial, trivial, trivial, fsPowProg_isDetFS _, trivial⟩,
    trivial⟩

private def evalPsiPureFold {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (rad gen : ℕ → ℕ) (idVal code : ℕ) : ℕ → ℕ × ℕ
  | 0 => (idVal, code)
  | m + 1 =>
    let (acc, rem) := evalPsiPureFold op rad gen idVal code m
    let acc' := ((fsPowPureStep op)^[Nat.log 2 n + 1] (acc, gen m, rem % rad m)).1
    (acc', rem / rad m)

/-- Pure functional semantics of `evalPsiProg n`: given `(op, t, idVal, arrK, arrGen)` from
a base state `s`, evaluates the deterministic `Fin n` output of `evalPsiProg n` on code `c`. -/
def evalPsiFn {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState) (c : Fin n) : Fin n :=
  ⟨(evalPsiPureFold op (s.arrs arrK) (s.arrs arrGen) (s.regs regTestId) c.val (s.regs regT)).1 % n,
    Nat.mod_lt _ (NeZero.pos n)⟩

private theorem evalPsiProg_spec_det {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {regCode regDst : ℕ} (hCode : regCode ≠ regPsiAcc) (s₀ : RAMState) :
    let res := (evalPsiProg n regCode regDst).execDetFS op s₀
    let t := s₀.regs regT
    let L := Nat.log 2 n + 1
    res.1.regs regDst =
      (evalPsiPureFold op (s₀.arrs arrK) (s₀.arrs arrGen) (s₀.regs regTestId)
        (s₀.regs regCode) t).1 % n ∧
    res.1.regs regDst < n ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regDst → (r < 167 ∨ 179 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2.1 ≤ t * (35 * L + 50) + 25 ∧
    res.2.2 ≤ t * (2 * L) := by
  set t := s₀.regs regT
  set L := Nat.log 2 n + 1
  set s1 := (s₀.setReg regPsiAcc (s₀.regs regTestId)).setReg regPsiRem (s₀.regs regCode)
  have hBodyDet : (evalPsiBody n).IsDetFS :=
    ⟨trivial, trivial, trivial, fsPowProg_isDetFS _, trivial⟩
  let Inv (m : ℕ) (u : RAMState) : Prop :=
    (u.regs regPsiAcc, u.regs regPsiRem) =
      evalPsiPureFold op (s₀.arrs arrK) (s₀.arrs arrGen) (s₀.regs regTestId) (s₀.regs regCode) m ∧
    u.arrs = s₀.arrs ∧
    (∀ r, (r < 167 ∨ 179 ≤ r) → u.regs r = s₀.regs r)
  have hStep : ∀ (i : ℕ) (u : RAMState), u.regs regPsiI = i → Inv i u →
      let r := (evalPsiBody n).execDetFS op u
      r.1.regs regPsiI = i ∧ r.1.regs regPsiILim = u.regs regPsiILim ∧
      Inv (i + 1) (r.1.setReg regPsiI (i + 1)) ∧ r.2.1 ≤ 35 * L + 40 ∧ r.2.2 ≤ 2 * L := by
    intro i u hI ⟨hPair, hArr, hReg⟩
    set u1 := ((u.setReg regPsiExp (u.regs regPsiRem % s₀.arrs arrK i)).setReg regPsiRem
      (u.regs regPsiRem / s₀.arrs arrK i)).setReg regPsiBase (s₀.arrs arrGen i)
    have hP := fsPowProg_spec_det op L u1
    have hbody : (evalPsiBody n).execDetFS op u =
        let r := (fsPowProg L).execDetFS op u1
        (r.1.setReg regPsiAcc (r.1.regs regPsiTmp), 13 + (r.2.1 + 2), r.2.2) := by
      simp only [evalPsiBody, ramSeq_cons_cons, ramSeq_singleton, execDetFS_assign,
        execDetFS_seq, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_div, RAMExpr.eval_mod,
        RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_div, RAMExpr.cost_mod, hI, hArr,
        RAMState.setReg_arrs, RAMState.setReg_regs_ne _ (by decide : regPsiRem ≠ regPsiExp),
        RAMState.setReg_regs_ne _ (by decide : regPsiI ≠ regPsiExp),
        RAMState.setReg_regs_ne _ (by decide : regPsiI ≠ regPsiRem), L, zero_add, add_zero]
      rcases (fsPowProg L).execDetFS op u1 with ⟨stP, cP, qP⟩
      exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    rw [hbody]; dsimp only
    refine ⟨by
        rw [RAMState.setReg_regs_ne _ (by decide : regPsiI ≠ regPsiAcc),
          hP.2.2.1 regPsiI (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [u1, hI],
      by
        rw [RAMState.setReg_regs_ne _ (by decide : regPsiILim ≠ regPsiAcc),
          hP.2.2.1 regPsiILim (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [u1],
      ⟨by
         simp only [RAMState.setReg_regs_ne _ (by decide : regPsiAcc ≠ regPsiI),
           RAMState.setReg_regs_ne _ (by decide : regPsiRem ≠ regPsiI),
           RAMState.setReg_regs_ne _ (by decide : regPsiRem ≠ regPsiAcc),
           RAMState.setReg_regs_same]
         rw [hP.1, hP.2.2.1 regPsiRem (by decide) (by decide) (by decide) (by decide) (by decide)]
         simp only [u1, RAMState.setReg_regs_ne _ (by decide : regPsiAcc ≠ regPsiBase),
           RAMState.setReg_regs_ne _ (by decide : regPsiAcc ≠ regPsiRem),
           RAMState.setReg_regs_ne _ (by decide : regPsiAcc ≠ regPsiExp),
           RAMState.setReg_regs_ne _ (by decide : regPsiExp ≠ regPsiBase),
           RAMState.setReg_regs_ne _ (by decide : regPsiExp ≠ regPsiRem),
           RAMState.setReg_regs_ne _ (by decide : regPsiRem ≠ regPsiBase),
           RAMState.setReg_regs_same, evalPsiPureFold, ← hPair, L],
       by simp [hP.2.1, u1, hArr],
       fun r hr => by
         rw [RAMState.setReg_regs_ne _ (by have : regPsiI = 167 := rfl; omega),
           RAMState.setReg_regs_ne _ (by have : regPsiAcc = 170 := rfl; omega),
           hP.2.2.1 r (by have : regPsiTmp = 178 := rfl; omega)
             (by have : regPsiCur = 174 := rfl; omega)
             (by have : regPsiE = 175 := rfl; omega) (by have : regPsiPI = 176 := rfl; omega)
             (by have : regPsiPLim = 177 := rfl; omega)]
         dsimp only [u1]
         rw [RAMState.setReg_regs_ne _ (by have : regPsiBase = 171 := rfl; omega),
           RAMState.setReg_regs_ne _ (by have : regPsiRem = 169 := rfl; omega),
           RAMState.setReg_regs_ne _ (by have : regPsiExp = 172 := rfl; omega)]
         exact hReg r hr⟩,
      by omega, hP.2.2.2.2⟩
  have hInitInv : Inv 0 ((s1.setReg regPsiILim (RAMExpr.eval s1 (.reg regT))).setReg regPsiI 0) :=
    ⟨by simp [s1, evalPsiPureFold],
     by simp [s1],
     fun r hr => by
       dsimp only [s1]
       rw [RAMState.setReg_regs_ne _ (by have : regPsiI = 167 := rfl; omega),
         RAMState.setReg_regs_ne _ (by have : regPsiILim = 168 := rfl; omega),
         RAMState.setReg_regs_ne _ (by have : regPsiRem = 169 := rfl; omega),
         RAMState.setReg_regs_ne _ (by have : regPsiAcc = 170 := rfl; omega)]⟩
  have hLoop := forUpProg_detFS_spec op (by decide : regPsiI ≠ regPsiILim) (.reg regT)
    (evalPsiBody n) s1 Inv hInitInv
    (fun i u _ hI hL hInv => by
      have hs := hStep i u hI hInv
      exact ⟨hs.1, hs.2.1.trans hL, hs.2.2.1⟩)
  have hLoopCost := forUpProg_detH_spec (fsHandleOracle op) (by decide : regPsiI ≠ regPsiILim)
    (.reg regT) (evalPsiBody n) s1 () (fun m u _ => Inv m u) (35 * L + 40) (2 * L) hInitInv
    (fun i u ω _ hI hL hInv => by
      cases ω
      have hs := hStep i u hI hInv
      have heq := RAMStmt.execDetH_fsHandleOracle op hBodyDet u
      dsimp only at heq hs
      exact ⟨by rw [congrArg Prod.fst heq]; exact hs.1,
        by rw [congrArg Prod.fst heq]; exact hs.2.1.trans hL,
        by rw [congrArg Prod.fst heq]; exact hs.2.2.1,
        by rw [congrArg (fun x => x.2.1) heq]; exact hs.2.2.2.1,
        by rw [congrArg (fun x => x.2.2) heq]; exact hs.2.2.2.2⟩)
  have hevT : RAMExpr.eval s1 (.reg regT) = t := by
    simp [s1, t]
  rw [hevT] at hLoop hLoopCost
  have hEqF := RAMStmt.execDetH_fsHandleOracle op
    (p := forUpProg regPsiI regPsiILim (.reg regT) (evalPsiBody n)) (forUpProg_isDetFS hBodyDet) s1
  dsimp only at hEqF
  have hfin : (evalPsiProg n regCode regDst).execDetFS op s₀ =
      let r := (forUpProg regPsiI regPsiILim (.reg regT) (evalPsiBody n)).execDetFS op s1
      (r.1.setReg regDst (r.1.regs regPsiAcc % n), 2 + (2 + (r.2.1 + 4)), r.2.2) := by
    simp only [evalPsiProg, ramSeq_cons_cons, ramSeq_singleton, execDetFS_assign, execDetFS_seq,
      RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_mod, RAMExpr.cost_const,
      RAMExpr.cost_reg, RAMExpr.cost_mod, RAMState.setReg_regs_ne _ hCode, zero_add, add_zero]
    rfl
  rw [hfin]; dsimp only
  have hc := hLoopCost.2.2.2.1; have hq := hLoopCost.2.2.2.2
  simp only [RAMExpr.cost_reg] at hc
  rw [congrArg (fun x => x.2.1) hEqF] at hc
  rw [congrArg (fun x => x.2.2) hEqF] at hq
  have hacc := congrArg Prod.fst hLoop.2.2.1
  dsimp only at hacc
  refine ⟨by rw [RAMState.setReg_regs_same, hacc],
    by rw [RAMState.setReg_regs_same]; exact Nat.mod_lt _ (NeZero.pos n),
    by simp [hLoop.2.2.2.1],
    fun r hd hr => by rw [RAMState.setReg_regs_ne _ hd]; exact hLoop.2.2.2.2 r hr,
    ?_, hq⟩
  have h1 : t * (35 * L + 40 + 7) ≤ t * (35 * L + 50) := Nat.mul_le_mul_left t (by omega)
  omega

/-- Universal `DetHandleOracle` preservation, range, step, and query bounds for `evalPsiProg n`. -/
theorem evalPsiProg_detH_bounds {G : Type} {opG : G → G → G}
    (O : DetHandleOracle G opG) {n : ℕ} [NeZero n]
    {regCode regDst : ℕ} (hCode : regCode ≠ regPsiAcc) (s₀ : RAMState) (ω₀ : O.Ω) :
    let res := (evalPsiProg n regCode regDst).execDetH O s₀ ω₀
    let t := s₀.regs regT
    let L := Nat.log 2 n + 1
    res.1.regs regDst < n ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regDst → (r < 167 ∨ 179 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ t * (35 * L + 50) + 25 ∧
    res.2.2.2 ≤ t * (2 * L) := by
  have hPowStep : ∀ u ω,
      let r := fsPowStep.execDetH O u ω
      r.1.arrs = u.arrs ∧
      (∀ reg, reg ≠ regPsiTmp → reg ≠ regPsiCur → reg ≠ regPsiE → r.1.regs reg = u.regs reg) ∧
      r.2.2.1 ≤ 24 ∧ r.2.2.2 ≤ 2 := by
    intro u ω
    have h1 : ∀ st ω',
        let r := (RAMStmt.ite (.mod (.reg regPsiE) (.const 2))
          (.oracleMul regPsiTmp (.reg regPsiTmp) (.reg regPsiCur)) .skip).execDetH O st ω'
        r.1.arrs = st.arrs ∧ (∀ reg, reg ≠ regPsiTmp → r.1.regs reg = st.regs reg) ∧
        r.2.2.1 ≤ 8 ∧ r.2.2.2 ≤ 1 := by
      intro st ω'; simp only [execDetH_skip, execDetH_ite, execDetH_oracleMul,
                     RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mod]
      split_ifs
      · rcases O.mulStep ω' (st.regs regPsiTmp) (st.regs regPsiCur) with ⟨a, ω1⟩
        exact ⟨by simp, fun reg h => by simp [h], by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨rfl, fun _ _ => rfl, by dsimp only; omega, by dsimp only; omega⟩
    have h2 : ∀ st ω',
        let r := (RAMStmt.ite (.lt (.const 0) (.reg regPsiE))
          (.oracleMul regPsiCur (.reg regPsiCur) (.reg regPsiCur)) .skip).execDetH O st ω'
        r.1.arrs = st.arrs ∧ (∀ reg, reg ≠ regPsiCur → r.1.regs reg = st.regs reg) ∧
        r.2.2.1 ≤ 8 ∧ r.2.2.2 ≤ 1 := by
      intro st ω'; simp only [execDetH_skip, execDetH_ite, execDetH_oracleMul,
                     RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
      split_ifs
      · rcases O.mulStep ω' (st.regs regPsiCur) (st.regs regPsiCur) with ⟨a, ω1⟩
        exact ⟨by simp, fun reg h => by simp [h], by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨rfl, fun _ _ => rfl, by dsimp only; omega, by dsimp only; omega⟩
    simp only [fsPowStep, ramSeq_cons_cons, ramSeq_singleton]
    rw [execDetH_seq]
    have h1u := h1 u ω
    rcases hr1 : (RAMStmt.ite (.mod (.reg regPsiE) (.const 2))
      (.oracleMul regPsiTmp (.reg regPsiTmp) (.reg regPsiCur)) .skip).execDetH O u ω with
      ⟨s1, ω1, c1, q1⟩
    rw [hr1] at h1u; dsimp only at h1u ⊢
    rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_const, RAMExpr.eval_reg,
                                          RAMExpr.eval_div, RAMExpr.cost_const, RAMExpr.cost_reg,
                                          RAMExpr.cost_div]
    set s2 := s1.setReg regPsiE (s1.regs regPsiE / 2)
    have h2u := h2 s2 ω1
    rcases hr2 : (RAMStmt.ite (.lt (.const 0) (.reg regPsiE))
      (.oracleMul regPsiCur (.reg regPsiCur) (.reg regPsiCur)) .skip).execDetH O s2 ω1 with
      ⟨s3, ω3, c3, q3⟩
    rw [hr2] at h2u; dsimp only at h2u ⊢
    exact ⟨h2u.1.trans (by simp [s2, h1u.1]),
      fun reg ht hc he => (h2u.2.1 reg hc).trans
        ((RAMState.setReg_regs_ne _ he _).trans (h1u.2.1 reg ht)),
      by omega, by omega⟩
  have hPow : ∀ bits u ω,
      let r := (fsPowProg bits).execDetH O u ω
      r.1.arrs = u.arrs ∧
      (∀ reg, reg ≠ regPsiTmp → reg ≠ regPsiCur → reg ≠ regPsiE → reg ≠ regPsiPI →
        reg ≠ regPsiPLim → r.1.regs reg = u.regs reg) ∧
      r.2.2.1 ≤ 35 * bits + 20 ∧ r.2.2.2 ≤ 2 * bits := by
    intro bits u ω
    set u1 := ((u.setReg regPsiTmp (u.regs regPsiAcc)).setReg regPsiCur
      (u.regs regPsiBase)).setReg regPsiE (u.regs regPsiExp)
    let PInv (_ : ℕ) (st : RAMState) (_ : O.Ω) : Prop :=
      st.arrs = u.arrs ∧
      (∀ reg, reg ≠ regPsiTmp → reg ≠ regPsiCur → reg ≠ regPsiE → reg ≠ regPsiPI →
        reg ≠ regPsiPLim → st.regs reg = u.regs reg)
    have hL := forUpProg_detH_spec O (by decide : regPsiPI ≠ regPsiPLim) (.const bits) fsPowStep
      u1 ω PInv 24 2
      ⟨by simp [u1], fun reg h1 h2 h3 h4 h5 => by
        simp [u1, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
          RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h4,
          RAMState.setReg_regs_ne _ h5]⟩
      (fun i st ω' _ hI hLim ⟨hA, hR⟩ => by
        have hs := hPowStep st ω'
        rcases hr : fsPowStep.execDetH O st ω' with ⟨s', ω'', c', q'⟩
        rw [hr] at hs; dsimp only at hs ⊢
        exact ⟨(hs.2.1 regPsiPI (by decide) (by decide) (by decide)).trans hI,
          (hs.2.1 regPsiPLim (by decide) (by decide) (by decide)).trans hLim,
          ⟨by simp [hs.1, hA], fun reg h1 h2 h3 h4 h5 => by
            rw [RAMState.setReg_regs_ne _ h4]
            exact (hs.2.1 reg h1 h2 h3).trans (hR reg h1 h2 h3 h4 h5)⟩,
          hs.2.2.1, hs.2.2.2⟩)
    simp only [fsPowProg, ramSeq_cons_cons, ramSeq_singleton]
    rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
    rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
    rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
    have hu1eq : (((u.setReg regPsiTmp (u.regs regPsiAcc)).setReg regPsiCur
        ((u.setReg regPsiTmp (u.regs regPsiAcc)).regs regPsiBase)).setReg regPsiE
        (((u.setReg regPsiTmp (u.regs regPsiAcc)).setReg regPsiCur
          ((u.setReg regPsiTmp (u.regs regPsiAcc)).regs regPsiBase)).regs regPsiExp)) = u1 := by
      simp [u1]
    rw [hu1eq]
    rcases hr : (forUpProg regPsiPI regPsiPLim (.const bits) fsPowStep).execDetH O u1 ω with
      ⟨sf, ωf, cf, qf⟩
    rw [hr] at hL; simp only [RAMExpr.eval_const, RAMExpr.cost_const] at hL ⊢
    exact ⟨hL.2.2.1.1, hL.2.2.1.2, by omega, by omega⟩
  set t := s₀.regs regT
  set L := Nat.log 2 n + 1
  set s1 := (s₀.setReg regPsiAcc (s₀.regs regTestId)).setReg regPsiRem (s₀.regs regCode)
  let Inv (_ : ℕ) (st : RAMState) (_ : O.Ω) : Prop :=
    st.arrs = s₀.arrs ∧ (∀ r, (r < 167 ∨ 179 ≤ r) → st.regs r = s₀.regs r)
  have hLoop := forUpProg_detH_spec O (by decide : regPsiI ≠ regPsiILim) (.reg regT)
    (evalPsiBody n) s1 ω₀ Inv (35 * L + 40) (2 * L)
    ⟨by simp [s1], fun r hr => by
      dsimp only [s1]
      rw [RAMState.setReg_regs_ne _ (by have : regPsiI = 167 := rfl; omega),
        RAMState.setReg_regs_ne _ (by have : regPsiILim = 168 := rfl; omega),
        RAMState.setReg_regs_ne _ (by have : regPsiRem = 169 := rfl; omega),
        RAMState.setReg_regs_ne _ (by have : regPsiAcc = 170 := rfl; omega)]⟩
    (fun i st ω' _ hI hLim ⟨hA, hR⟩ => by
      simp only [evalPsiBody, ramSeq_cons_cons, ramSeq_singleton]
      rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.eval_load,
                                            RAMExpr.eval_mod, RAMExpr.cost_reg,
                                            RAMExpr.cost_load, RAMExpr.cost_mod]
      rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.eval_load,
                                            RAMExpr.eval_div, RAMExpr.cost_reg,
                                            RAMExpr.cost_load, RAMExpr.cost_div]
      rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.eval_load,
                                            RAMExpr.cost_reg, RAMExpr.cost_load]
      set u1 := ((st.setReg regPsiExp (st.regs regPsiRem % st.arrs arrK (st.regs regPsiI))).setReg
        regPsiRem (((st.setReg regPsiExp _).regs regPsiRem) /
          ((st.setReg regPsiExp _).arrs arrK ((st.setReg regPsiExp _).regs regPsiI)))).setReg
        regPsiBase (((st.setReg regPsiExp _).setReg regPsiRem _).arrs arrGen
          (((st.setReg regPsiExp _).setReg regPsiRem _).regs regPsiI))
      have hP := hPow L u1 ω'
      rw [execDetH_seq]
      rcases hrP : (fsPowProg L).execDetH O u1 ω' with ⟨sp, ωp, cp, qp⟩
      rw [hrP] at hP; dsimp only at hP ⊢
      rw [execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
      refine ⟨by
          rw [RAMState.setReg_regs_ne _ (by decide : regPsiI ≠ regPsiAcc),
            hP.2.1 regPsiI (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [u1, hI],
        by
          rw [RAMState.setReg_regs_ne _ (by decide : regPsiILim ≠ regPsiAcc),
            hP.2.1 regPsiILim (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp [u1, hLim],
        ⟨by simp [hP.1, u1, hA], fun r hr => by
          rw [RAMState.setReg_regs_ne _ (by have : regPsiI = 167 := rfl; omega),
            RAMState.setReg_regs_ne _ (by have : regPsiAcc = 170 := rfl; omega),
            hP.2.1 r (by have : regPsiTmp = 178 := rfl; omega)
              (by have : regPsiCur = 174 := rfl; omega)
              (by have : regPsiE = 175 := rfl; omega) (by have : regPsiPI = 176 := rfl; omega)
              (by have : regPsiPLim = 177 := rfl; omega)]
          dsimp only [u1]
          rw [RAMState.setReg_regs_ne _ (by have : regPsiBase = 171 := rfl; omega),
            RAMState.setReg_regs_ne _ (by have : regPsiRem = 169 := rfl; omega),
            RAMState.setReg_regs_ne _ (by have : regPsiExp = 172 := rfl; omega)]
          exact hR r hr⟩,
        by omega, by omega⟩)
  have hevT : RAMExpr.eval s1 (.reg regT) = t := by
    simp [s1, t]
  rw [hevT] at hLoop
  simp only [evalPsiProg, ramSeq_cons_cons, ramSeq_singleton]
  rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
  rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
  have hs1eq : (s₀.setReg regPsiAcc (s₀.regs regTestId)).setReg regPsiRem
      ((s₀.setReg regPsiAcc (s₀.regs regTestId)).regs regCode) = s1 := by
    simp [s1, RAMState.setReg_regs_ne _ hCode]
  rw [hs1eq, execDetH_seq]
  rcases hrL : (forUpProg regPsiI regPsiILim (.reg regT) (evalPsiBody n)).execDetH O s1 ω₀ with
    ⟨sf, ωf, cf, qf⟩
  rw [hrL] at hLoop; simp only [RAMExpr.cost_reg] at hLoop ⊢
  rw [execDetH_assign]; simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_mod,
                          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mod]
  refine ⟨by rw [RAMState.setReg_regs_same]; exact Nat.mod_lt _ (NeZero.pos n),
    by simp [hLoop.2.2.1.1],
    fun r hd hr => by rw [RAMState.setReg_regs_ne _ hd]; exact hLoop.2.2.1.2 r hr,
    ?_, by omega⟩
  have h1 : t * (35 * L + 40 + 7) ≤ t * (35 * L + 50) := Nat.mul_le_mul_left t (by omega)
  omega

/-- Magma-independent preservation, range, step, and query bounds for `evalPsiProg n`. -/
theorem evalPsiProg_bounds {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {regCode regDst : ℕ} (hCode : regCode ≠ regPsiAcc) (s₀ : RAMState) :
    let res := (evalPsiProg n regCode regDst).execDetFS op s₀
    let t := s₀.regs regT
    let L := Nat.log 2 n + 1
    res.1.regs regDst < n ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regDst → (r < 167 ∨ 179 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2.1 ≤ t * (35 * L + 50) + 25 ∧
    res.2.2 ≤ t * (2 * L) :=
  (evalPsiProg_spec_det op hCode s₀).2

/-- `evalPsiProg n regCode regDst` outputs `(evalPsiFn op sBase c).val` for any state `s` agreeing
with `sBase` on `regT`, `regTestId`, `arrK`, `arrGen` and holding `c.val` in `regCode`. -/
theorem evalPsiProg_eq_evalPsiFn {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {regCode regDst : ℕ} (hCode : regCode ≠ regPsiAcc) (sBase s : RAMState) (c : Fin n)
    (hT : s.regs regT = sBase.regs regT) (hId : s.regs regTestId = sBase.regs regTestId)
    (hK : s.arrs arrK = sBase.arrs arrK) (hGen : s.arrs arrGen = sBase.arrs arrGen)
    (hC : s.regs regCode = c.val) :
    ((evalPsiProg n regCode regDst).execDetFS op s).1.regs regDst =
      (evalPsiFn op sBase c).val := by
  have hs := (evalPsiProg_spec_det (regDst := regDst) op hCode s).1
  rw [hs, hT, hId, hK, hGen, hC]; rfl

/-- Group correctness of `evalPsiFn`: on any finite abelian group `(Fin n, g.mul)` with
`OSValid n s`, `s.regs regTestId = (1 : OnGroup g).val`, and triangular relations `hrel`,
`evalPsiFn g.mul s c` equals `onGroupEquiv g (evalHom ... ((monomialCodeEquiv ...).symm c))`. -/
theorem evalPsiFn_eq_evalHom {n : ℕ} [NeZero n] (g : CommGroup (Fin n)) (s : RAMState)
    (hOS : OSValid n s) (hidEq : s.regs regTestId = (1 : OnGroup g).val)
    (hrel : ∀ i : Fin (s.regs regT),
      ((onGroupEquiv g).symm ⟨s.arrs arrGen i.val, hOS.2.2.2.2.2 i.val i.isLt⟩) ^
        (s.arrs arrK i.val) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (s.regs regT) => j < i),
        ((onGroupEquiv g).symm ⟨s.arrs arrGen j.val, hOS.2.2.2.2.2 j.val j.isLt⟩) ^
          (s.arrs arrL (i.val * s.regs regT + j.val)))
    (c : Fin n) :
    let t := s.regs regT
    let K : Fin t → ℕ := fun i => s.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
    let hK : ∀ i, 0 < K i := fun i =>
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (hOS.2.1 i.val i.isLt)
    let a : Fin t → OnGroup g := fun i =>
      (onGroupEquiv g).symm ⟨s.arrs arrGen i.val, hOS.2.2.2.2.2 i.val i.isLt⟩
    let hprod : ∏ i : Fin t, K i = n := hOS.toData.2.2.1
    evalPsiFn g.mul s c =
      onGroupEquiv g
        (evalHom K L hK a hrel ((monomialCodeEquiv K L hK).symm (c.cast hprod.symm))) := by
  intro t K L hK a hprod
  let gen : ℕ → OnGroup g := fun i =>
    if h : i < t then (onGroupEquiv g).symm ⟨s.arrs arrGen i, hOS.2.2.2.2.2 i h⟩ else 1
  have hfold : ∀ m ≤ t,
      evalPsiPureFold g.mul (s.arrs arrK) (s.arrs arrGen) (s.regs regTestId) c.val m =
        ((onGroupEquiv g (mixedRadixProd (s.arrs arrK) gen m c.val)).val,
         c.val / ∏ j ∈ Finset.range m, s.arrs arrK j) := by
    intro m hm
    induction m with
    | zero =>
      simp only [evalPsiPureFold, mixedRadixProd_zero, Finset.range_zero, Finset.prod_empty,
        Nat.div_one, hidEq, onGroupEquiv_apply]
    | succ k ih =>
      have hkt : k < t := by omega
      have hih := ih (by omega)
      simp only [evalPsiPureFold, hih]
      have hgen_eq : s.arrs arrGen k = (onGroupEquiv g (gen k)).val := by
        simp [gen, hkt]
      have hKkle : s.arrs arrK k ≤ n := by
        rw [← hOS.2.2.1]
        have hmem : k ∈ Finset.range t := Finset.mem_range.mpr hkt
        rw [← Finset.mul_prod_erase _ _ hmem]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j hj => by
          have := hOS.2.1 j (Finset.mem_range.mp (Finset.mem_erase.mp hj).2); omega)
      have hmodlt : (c.val / ∏ j ∈ Finset.range k, s.arrs arrK j) % s.arrs arrK k <
          2 ^ (Nat.log 2 n + 1) := by
        have h1 : (c.val / ∏ j ∈ Finset.range k, s.arrs arrK j) % s.arrs arrK k < s.arrs arrK k :=
          Nat.mod_lt _ (by have := hOS.2.1 k hkt; omega)
        have h2 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
        omega
      rw [hgen_eq, fsPowPureStep_iter_group g (Nat.log 2 n + 1) _ (gen k) _ hmodlt]
      refine Prod.ext ?_ (by rw [Nat.div_div_eq_div_mul, Finset.prod_range_succ])
      dsimp only
      rw [mixedRadixProd_eq, mixedRadixProd_eq, Finset.prod_range_succ]; rfl
  apply Fin.ext
  dsimp only [evalPsiFn]
  rw [hfold t le_rfl, Nat.mod_eq_of_lt (onGroupEquiv g _).isLt]
  have heval := evalHom_monomialCodeEquiv_symm K L hK a hrel (s.arrs arrK) gen
    (fun _ => rfl) (fun i => by simp [gen, i.isLt, a])
    (c.cast hprod.symm : Fin (∏ i : Fin t, K i))
  simp only [Fin.val_cast] at heval
  rw [← heval]

end Papers.arxiv_2606_23162

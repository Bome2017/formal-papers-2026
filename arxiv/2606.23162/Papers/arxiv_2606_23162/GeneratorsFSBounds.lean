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

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic FS-RAM Semantics and Universal Bounds for `generatorsFSProg`

Provides deterministic FS-model operational semantics (`RAMStmt.IsDetFS`, `RAMStmt.execDetFS`,
`RAMStmt.fsEval_compileFS_of_isDetFS`, `forUpProg_detFS_spec`), the Oracle RAM program
`generatorsFSProg n` implementing Bshouty's deterministic **Generators** algorithm
(`Lemma \ref{AlgGabelian21}`, FS part, `main.tex:206-218`), and its universal worst-case query
(`≤ 3 * n`) and step (`O(n log n)`) bounds across all oracle responses.

## Main definitions

* `RAMStmt.IsDetFS`, `RAMStmt.execDetFSLoop`, `RAMStmt.execDetFS`: deterministic FS-RAM semantics.
* `arrGen`, `arrInH`, `arrHList`, `arrCoord`, `arrPow`, `arrLFlat`, `regM`, `regId`, `regOk`,
  `regBudget`, `regB`: RAM layout for `generatorsFSProg`.
* `genFSInitProg`, `genFSOrderBody`, `genFSCosetInnerBody`, `genFSStepProg`, `genFSMainProg`,
  `genFSPackProg`, `generatorsFSProg`: deterministic FS-model generator-discovery RAM program.

## Main results

* `RAMStmt.fsEval_compileFS_of_isDetFS`: exact point-mass equivalence between `fsEval (compileFS)`
  and `execDetFS`.
* `forUpProg_detFS_spec`: deterministic FS-RAM loop invariant specification.
* `compileLoop_support_potential`: potential-function worst-case support bound for `compileLoop`.
* `generatorsFSProg_support_bounds`, `generatorsFSProg_isQueryBounded`: universal `≤ 3 * n` query
  bound and `O(n log n)` RAM step bound across every supported execution path.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Deterministic FS-RAM Semantics (`IsDetFS`, `execDetFS`) -/

/-- A `RAMStmt` is a deterministic FS-model program if it uses no `.rand` or `.oracleSample`. -/
@[expose]
def RAMStmt.IsDetFS : RAMStmt → Prop
  | .skip => True
  | .assign _ _ => True
  | .store _ _ _ => True
  | .seq s₁ s₂ => s₁.IsDetFS ∧ s₂.IsDetFS
  | .ite _ s₁ s₂ => s₁.IsDetFS ∧ s₂.IsDetFS
  | .whileBound _ _ body => body.IsDetFS
  | .rand _ _ => False
  | .oracleSample _ => False
  | .oracleMul _ _ _ => True

/-- Every pure `RAMStmt` is a deterministic FS-model program. -/
theorem RAMStmt.IsPure.isDetFS {p : RAMStmt} (hp : p.IsPure) : p.IsDetFS := by
  induction p with
  | skip => trivial
  | assign _ _ => trivial
  | store _ _ _ => trivial
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | ite _ _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | whileBound _ _ _ ih => exact ih hp
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ => exact False.elim hp

/-- `ramSeq` of deterministic FS statements is deterministic FS. -/
theorem ramSeq_isDetFS {l : List RAMStmt} (hl : ∀ s ∈ l, s.IsDetFS) : (ramSeq l).IsDetFS := by
  induction l with
  | nil => trivial
  | cons a tl ih =>
    cases tl with
    | nil => exact hl a List.mem_cons_self
    | cons b tl' =>
      exact ⟨hl a List.mem_cons_self, ih fun s hs => hl s (List.mem_cons_of_mem a hs)⟩

/-- `forUpProg` is deterministic FS whenever its body is. -/
theorem forUpProg_isDetFS {regIdx regLim : ℕ} {limit : RAMExpr} {body : RAMStmt}
    (hb : body.IsDetFS) : (forUpProg regIdx regLim limit body).IsDetFS :=
  ⟨trivial, trivial, hb, trivial⟩

/-- Loop helper for deterministic FS-RAM execution against `op : Fin n → Fin n → Fin n`. -/
@[expose]
def RAMStmt.execDetFSLoop (step : RAMState → RAMState × ℕ × ℕ) (cond : RAMExpr) :
    ℕ → RAMState → RAMState × ℕ × ℕ
  | 0, s => (s, 1, 0)
  | k + 1, s =>
    if cond.eval s ≠ 0 then
      let (s₁, c₁, q₁) := step s
      let (s₂, c₂, q₂) := execDetFSLoop step cond k s₁
      (s₂, cond.cost + c₁ + c₂, q₁ + q₂)
    else
      (s, cond.cost + 1, 0)

/-- Deterministic operational semantics for FS-model `RAMStmt` programs against a Cayley table
`op : Fin n → Fin n → Fin n`, returning `(finalState, exactSteps, exactQueries)`. -/
@[expose]
def RAMStmt.execDetFS {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState) :
    RAMStmt → RAMState × ℕ × ℕ
  | .skip => (s, 1, 0)
  | .assign r e => (s.setReg r (e.eval s), 1 + e.cost, 0)
  | .store a idx val => (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost, 0)
  | .seq s₁ s₂ =>
    let (st₁, c₁, q₁) := s₁.execDetFS op s
    let (st₂, c₂, q₂) := s₂.execDetFS op st₁
    (st₂, c₁ + c₂, q₁ + q₂)
  | .ite cond s₁ s₂ =>
    if cond.eval s ≠ 0 then
      let (st, c, q) := s₁.execDetFS op s
      (st, cond.cost + c, q)
    else
      let (st, c, q) := s₂.execDetFS op s
      (st, cond.cost + c, q)
  | .whileBound maxIter cond body =>
    let k := maxIter.eval s
    let (st, c, q) := execDetFSLoop (fun st => body.execDetFS op st) cond k s
    (st, maxIter.cost + c, q)
  | .rand _ e => (s, 1 + e.cost, 0)
  | .oracleSample _ => (s, 1, 0)
  | .oracleMul r e₁ e₂ =>
    let v₁ : Fin n := ⟨e₁.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩
    let v₂ : Fin n := ⟨e₂.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩
    (s.setReg r (op v₁ v₂).val, 1 + e₁.cost + e₂.cost, 1)

/-- Zero-iteration reduction for `execDetFSLoop`. -/
theorem execDetFSLoop_zero (step : RAMState → RAMState × ℕ × ℕ) (cond : RAMExpr)
    (s : RAMState) : RAMStmt.execDetFSLoop step cond 0 s = (s, 1, 0) := rfl

/-- Successor-iteration reduction for `execDetFSLoop`. -/
theorem execDetFSLoop_succ (step : RAMState → RAMState × ℕ × ℕ) (cond : RAMExpr)
    (k : ℕ) (s : RAMState) :
    RAMStmt.execDetFSLoop step cond (k + 1) s =
      if cond.eval s ≠ 0 then
        let (s₁, c₁, q₁) := step s
        let (s₂, c₂, q₂) := RAMStmt.execDetFSLoop step cond k s₁
        (s₂, cond.cost + c₁ + c₂, q₁ + q₂)
      else (s, cond.cost + 1, 0) := rfl

/-- Reduction lemma for `execDetFS` on `.skip`. -/
@[simp] theorem execDetFS_skip {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState) :
    RAMStmt.execDetFS op s .skip = (s, 1, 0) := rfl

/-- Reduction lemma for `execDetFS` on `.assign`. -/
@[simp] theorem execDetFS_assign {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (r : ℕ) (e : RAMExpr) :
    RAMStmt.execDetFS op s (.assign r e) = (s.setReg r (e.eval s), 1 + e.cost, 0) := rfl

/-- Reduction lemma for `execDetFS` on `.store`. -/
@[simp] theorem execDetFS_store {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (a : ℕ) (idx val : RAMExpr) :
    RAMStmt.execDetFS op s (.store a idx val) =
      (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost, 0) := rfl

/-- Reduction lemma for `execDetFS` on `.seq`. -/
@[simp] theorem execDetFS_seq {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (p q : RAMStmt) :
    RAMStmt.execDetFS op s (.seq p q) =
      let (s₁, c₁, q₁) := p.execDetFS op s
      let (s₂, c₂, q₂) := q.execDetFS op s₁
      (s₂, c₁ + c₂, q₁ + q₂) := rfl

/-- Reduction lemma for `execDetFS` on `.ite`. -/
@[simp] theorem execDetFS_ite {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (cond : RAMExpr) (tBranch fBranch : RAMStmt) :
    RAMStmt.execDetFS op s (.ite cond tBranch fBranch) =
      if cond.eval s ≠ 0 then
        let (s₁, c₁, q₁) := tBranch.execDetFS op s
        (s₁, cond.cost + c₁, q₁)
      else
        let (s₁, c₁, q₁) := fBranch.execDetFS op s
        (s₁, cond.cost + c₁, q₁) := rfl

/-- Reduction lemma for `execDetFS` on `.whileBound`. -/
@[simp] theorem execDetFS_whileBound {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) (s : RAMState)
    (maxIter cond : RAMExpr) (body : RAMStmt) :
    RAMStmt.execDetFS op s (.whileBound maxIter cond body) =
      let k := maxIter.eval s
      let (st, c, q) := RAMStmt.execDetFSLoop (fun st => body.execDetFS op st) cond k s
      (st, maxIter.cost + c, q) := rfl

/-- Reduction lemma for `execDetFS` on `.oracleMul`. -/
@[simp] theorem execDetFS_oracleMul {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (s : RAMState) (r : ℕ) (e₁ e₂ : RAMExpr) :
    RAMStmt.execDetFS op s (.oracleMul r e₁ e₂) =
      (s.setReg r (op ⟨e₁.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩
                      ⟨e₂.eval s % n, Nat.mod_lt _ (NeZero.pos n)⟩).val,
        1 + e₁.cost + e₂.cost, 1) := rfl

/-- Distinct rows `y₁ ≠ y₂` in a flattened stride-`B` matrix never collide for columns `< B`. -/
theorem mul_add_ne_of_ne_lt {B y₁ y₂ j₁ j₂ : ℕ} (hy : y₁ ≠ y₂)
    (hj₁ : j₁ < B) (hj₂ : j₂ < B) : y₁ * B + j₁ ≠ y₂ * B + j₂ := by
  intro h
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have h1 : (y₁ + 1) * B ≤ y₂ * B := Nat.mul_le_mul_right B (by omega)
    rw [add_mul, one_mul] at h1; omega
  · have h1 : (y₂ + 1) * B ≤ y₁ * B := Nat.mul_le_mul_right B (by omega)
    rw [add_mul, one_mul] at h1; omega

private theorem execDetFSLoop_pure {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {body : RAMStmt}
    (hb : ∀ st, body.execDetFS op st = ((body.execPure st).1, (body.execPure st).2, 0))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) :
    RAMStmt.execDetFSLoop (fun st => body.execDetFS op st) cond k s =
      ((RAMStmt.execPureLoop (fun st => body.execPure st) cond k s).1,
        (RAMStmt.execPureLoop (fun st => body.execPure st) cond k s).2, 0) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [RAMStmt.execDetFSLoop, RAMStmt.execPureLoop_succ]
    split_ifs
    · rw [hb s, ih]; simp
    · rfl

/-- On pure `RAMStmt`s, `execDetFS op` agrees identically with `execPure` and makes `0` queries. -/
theorem RAMStmt.execDetFS_pure {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {p : RAMStmt} (hp : p.IsPure) (s : RAMState) :
    p.execDetFS op s = ((p.execPure s).1, (p.execPure s).2, 0) := by
  induction p generalizing s with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ _ => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [execDetFS, RAMStmt.execPure_seq, ih₁ hp.1 s, ih₂ hp.2, add_zero]
  | ite _ _ _ ih₁ ih₂ =>
    simp only [execDetFS, RAMStmt.execPure_ite]
    split_ifs
    · simp only [ih₁ hp.1 s]
    · simp only [ih₂ hp.2 s]
  | whileBound _ _ _ ih =>
    simp only [execDetFS, RAMStmt.execPure_whileBound, execDetFSLoop_pure op (fun st => ih hp st)]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ => exact False.elim hp

private theorem fsEval_compileLoop_detFS {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {body : RAMStmt}
    (hbody : ∀ st, fsEval (body.compileFS n st) op = PMF.pure (body.execDetFS op st))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) :
    fsEval (RAMStmt.compileLoop (fun st => body.compileFS n st) cond k s) op =
      PMF.pure (RAMStmt.execDetFSLoop (fun st => body.execDetFS op st) cond k s) := by
  induction k generalizing s with
  | zero => simp only [RAMStmt.compileLoop_zero, RAMStmt.execDetFSLoop, fsEval_pure]
  | succ k ih =>
    simp only [RAMStmt.compileLoop_succ, RAMStmt.execDetFSLoop]
    split_ifs
    · rw [fsEval_bind, hbody s, PMF.pure_bind, fsEval_bind, ih, PMF.pure_bind, fsEval_pure]
    · exact fsEval_pure _ op

/-- Executing a deterministic FS-RAM program via `fsEval (p.compileFS n s) op` yields the exact
point mass `PMF.pure (p.execDetFS op s)`. -/
theorem RAMStmt.fsEval_compileFS_of_isDetFS {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {p : RAMStmt} (hp : p.IsDetFS) (s : RAMState) :
    fsEval (p.compileFS n s) op = PMF.pure (p.execDetFS op s) := by
  induction p generalizing s with
  | skip => rw [compileFS_skip]; exact fsEval_pure _ op
  | assign _ _ => rw [compileFS_assign]; exact fsEval_pure _ op
  | store _ _ _ => rw [compileFS_store]; exact fsEval_pure _ op
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [compileFS_seq, execDetFS, fsEval_bind, ih₁ hp.1 s, PMF.pure_bind, ih₂ hp.2,
      fsEval_pure]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [compileFS_ite, execDetFS]
    split_ifs
    · rw [fsEval_bind, ih₁ hp.1 s, PMF.pure_bind, fsEval_pure]
    · rw [fsEval_bind, ih₂ hp.2 s, PMF.pure_bind, fsEval_pure]
  | whileBound maxIter cond body ih =>
    simp only [compileFS_whileBound, execDetFS, fsEval_bind,
      fsEval_compileLoop_detFS op (fun st => ih hp st), PMF.pure_bind, fsEval_pure]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul r e₁ e₂ =>
    simp only [compileFS_oracleMul, execDetFS, fsEval_bind, fsEval_query, PMF.pure_bind,
      fsEval_pure]

/-! ### Deterministic Loop Spec & Clean Support-Unpacking Lemmas -/

/-- Invariant specification for `forUpProg` under deterministic FS-RAM execution. -/
theorem forUpProg_detFS_spec {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {regIdx regLim : ℕ} (hne : regIdx ≠ regLim) (limit : RAMExpr) (body : RAMStmt)
    (s₀ : RAMState) (Inv : ℕ → RAMState → Prop)
    (hinit : Inv 0 ((s₀.setReg regLim (limit.eval s₀)).setReg regIdx 0))
    (hstep : ∀ i s, i < limit.eval s₀ → s.regs regIdx = i → s.regs regLim = limit.eval s₀ →
      Inv i s →
      (body.execDetFS op s).1.regs regIdx = i ∧
      (body.execDetFS op s).1.regs regLim = limit.eval s₀ ∧
      Inv (i + 1) ((body.execDetFS op s).1.setReg regIdx (i + 1))) :
    let res := (forUpProg regIdx regLim limit body).execDetFS op s₀
    res.1.regs regIdx = limit.eval s₀ ∧
    res.1.regs regLim = limit.eval s₀ ∧
    Inv (limit.eval s₀) res.1 := by
  set N := limit.eval s₀
  set s₁ := (s₀.setReg regLim N).setReg regIdx 0
  let stepBody : RAMStmt := .seq body (.assign regIdx (.add (.reg regIdx) (.const 1)))
  have hloop : ∀ (rem i : ℕ) (s : RAMState), i + rem = N →
      s.regs regIdx = i → s.regs regLim = N → Inv i s →
      let r := RAMStmt.execDetFSLoop (fun st => stepBody.execDetFS op st)
        (.lt (.reg regIdx) (.reg regLim)) rem s
      r.1.regs regIdx = N ∧ r.1.regs regLim = N ∧ Inv N r.1 := by
    intro rem
    induction rem with
    | zero =>
      intro i s hsum hi hl hinv
      have hiN : i = N := by omega
      subst hiN; exact ⟨hi, hl, hinv⟩
    | succ rem ih =>
      intro i s hsum hi hl hinv
      have hlt : i < N := by omega
      obtain ⟨hbIdx, hbLim, hbInv⟩ := hstep i s hlt hi hl hinv
      have hcond : (RAMExpr.lt (.reg regIdx) (.reg regLim)).eval s ≠ 0 := by
        simp [hi, hl, hlt]
      have hsb : (stepBody.execDetFS op s).1 = (body.execDetFS op s).1.setReg regIdx (i + 1) := by
        simp [stepBody, execDetFS_seq, execDetFS_assign, hbIdx]
      have hstep_st : (RAMStmt.execDetFSLoop (fun st => stepBody.execDetFS op st)
            (.lt (.reg regIdx) (.reg regLim)) (rem + 1) s).1 =
          (RAMStmt.execDetFSLoop (fun st => stepBody.execDetFS op st)
            (.lt (.reg regIdx) (.reg regLim)) rem
            ((body.execDetFS op s).1.setReg regIdx (i + 1))).1 := by
        rw [execDetFSLoop_succ]
        split_ifs
        dsimp only; rw [← hsb]
      dsimp only
      rw [hstep_st]
      exact ih (i + 1) _ (by omega) (by simp) (by simp [hne.symm, hbLim]) hbInv
  have h1 := hloop N 0 s₁ (Nat.zero_add N) (by simp [s₁]) (by simp [s₁, hne.symm]) hinit
  have hstate : ((forUpProg regIdx regLim limit body).execDetFS op s₀).1 =
      (RAMStmt.execDetFSLoop (fun st => stepBody.execDetFS op st)
        (.lt (.reg regIdx) (.reg regLim)) N s₁).1 := by
    simp only [forUpProg_eq, execDetFS_seq, RAMStmt.execDetFS, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_add, s₁, N, RAMState.setReg_regs_ne _ hne.symm,
      RAMState.setReg_regs_same, stepBody]
  dsimp only; rw [hstate]; exact h1

private theorem mem_support_compileFS_skip {n : ℕ} [NeZero n] {s s' : RAMState} {c q : ℕ}
    (h : (s', c, q) ∈ (RAMStmt.skip.compileFS n s).support) :
    s' = s ∧ c = 1 ∧ q = 0 := by
  simpa [RAMStmt.compileFS_skip, OracleComp.support, Prod.mk.injEq] using h

private theorem mem_support_compileFS_assign {n : ℕ} [NeZero n] {s s' : RAMState} {r c q : ℕ}
    {e : RAMExpr} (h : (s', c, q) ∈ ((RAMStmt.assign r e).compileFS n s).support) :
    s' = s.setReg r (e.eval s) ∧ c = 1 + e.cost ∧ q = 0 := by
  simpa [RAMStmt.compileFS_assign, OracleComp.support, Prod.mk.injEq] using h

private theorem mem_support_compileFS_store {n : ℕ} [NeZero n] {s s' : RAMState} {a c q : ℕ}
    {idx val : RAMExpr} (h : (s', c, q) ∈ ((RAMStmt.store a idx val).compileFS n s).support) :
    s' = s.setArr a (idx.eval s) (val.eval s) ∧ c = 1 + idx.cost + val.cost ∧ q = 0 := by
  simpa [RAMStmt.compileFS_store, OracleComp.support, Prod.mk.injEq] using h

private theorem mem_support_compileFS_seq {n : ℕ} [NeZero n] {s s' : RAMState} {c q : ℕ}
    {p₁ p₂ : RAMStmt} (h : (s', c, q) ∈ ((p₁.seq p₂).compileFS n s).support) :
    ∃ s₁ c₁ q₁ c₂ q₂,
      (s₁, c₁, q₁) ∈ (p₁.compileFS n s).support ∧
      (s', c₂, q₂) ∈ (p₂.compileFS n s₁).support ∧
      c = c₁ + c₂ ∧ q = q₁ + q₂ := by
  simp only [RAMStmt.compileFS_seq, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨s₁, c₁, q₁⟩, h₁, ⟨s₂, c₂, q₂⟩, h₂, rfl, rfl, rfl⟩
  exact ⟨s₁, c₁, q₁, c₂, q₂, h₁, h₂, rfl, rfl⟩

private theorem mem_support_compileFS_ite {n : ℕ} [NeZero n] {s s' : RAMState} {c q : ℕ}
    {cond : RAMExpr} {p₁ p₂ : RAMStmt}
    (h : (s', c, q) ∈ ((RAMStmt.ite cond p₁ p₂).compileFS n s).support) :
    (cond.eval s ≠ 0 ∧ ∃ ct, (s', ct, q) ∈ (p₁.compileFS n s).support ∧ c = cond.cost + ct) ∨
    (cond.eval s = 0 ∧ ∃ ct, (s', ct, q) ∈ (p₂.compileFS n s).support ∧ c = cond.cost + ct) := by
  simp only [RAMStmt.compileFS_ite] at h
  split_ifs at h with hc
  · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨st, ct, qt⟩, hr, rfl, rfl, rfl⟩
    exact Or.inl ⟨hc, ct, hr, rfl⟩
  · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨st, ct, qt⟩, hr, rfl, rfl, rfl⟩
    exact Or.inr ⟨not_not.mp hc, ct, hr, rfl⟩

private theorem mem_support_compileFS_whileBound {n : ℕ} [NeZero n] {s s' : RAMState} {c q : ℕ}
    {m cond : RAMExpr} {body : RAMStmt}
    (h : (s', c, q) ∈ ((RAMStmt.whileBound m cond body).compileFS n s).support) :
    ∃ ct,
      (s', ct, q) ∈ (RAMStmt.compileLoop (fun x => body.compileFS n x) cond (m.eval s) s).support ∧
      c = m.cost + ct := by
  simp only [RAMStmt.compileFS_whileBound, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨st, ct, qt⟩, hr, rfl, rfl, rfl⟩
  exact ⟨ct, hr, rfl⟩

private theorem mem_support_compileFS_oracleMul {n : ℕ} [NeZero n] {s s' : RAMState} {r c q : ℕ}
    {e₁ e₂ : RAMExpr} (h : (s', c, q) ∈ ((RAMStmt.oracleMul r e₁ e₂).compileFS n s).support) :
    ∃ ans : Fin n, s' = s.setReg r ans.val ∧ c = 1 + e₁.cost + e₂.cost ∧ q = 1 := by
  simp only [RAMStmt.compileFS_oracleMul, OracleComp.support, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨ans, _, hs', hc', hq'⟩
  exact ⟨ans, hs', hc', hq'⟩

private theorem mem_support_compileFS_pure {n : ℕ} [NeZero n] {s s' : RAMState} {c q : ℕ}
    {p : RAMStmt} (hp : p.IsPure) (h : (s', c, q) ∈ (p.compileFS n s).support) :
    s' = (p.execPure s).1 ∧ c = (p.execPure s).2 ∧ q = 0 := by
  rw [p.compileFS_pure hp s] at h
  simpa [OracleComp.support, Prod.mk.injEq] using h

/-- General support-level potential bound for `compileLoop`. -/
theorem compileLoop_support_potential {n : ℕ} [NeZero n]
    {body : RAMStmt} {cond : RAMExpr} {P : RAMState → Prop}
    {Φ B : RAMState → ℕ} {unitC : ℕ}
    (hbody : ∀ s res, P s → cond.eval s ≠ 0 → res ∈ (body.compileFS n s).support →
      P res.1 ∧
      res.2.2 + B res.1 ≤ B s ∧
      Φ res.1 + 1 ≤ Φ s ∧
      res.2.1 + cond.cost ≤ unitC * (Φ s - Φ res.1))
    (k : ℕ) (s : RAMState) (hP : P s) :
    ∀ res ∈ (RAMStmt.compileLoop (fun st => body.compileFS n st) cond k s).support,
      P res.1 ∧
      res.2.2 + B res.1 ≤ B s ∧
      Φ res.1 ≤ Φ s ∧
      res.2.1 ≤ unitC * (Φ s - Φ res.1) + (cond.cost + 1) ∧
      (1 ≤ k → cond.eval s ≠ 0 → Φ res.1 + 1 ≤ Φ s) := by
  induction k generalizing s with
  | zero =>
    intro res hres
    have hEq : res = (s, 1, 0) := by
      simpa [RAMStmt.compileLoop_zero, OracleComp.support] using hres
    subst hEq; dsimp only
    exact ⟨hP, by simp, le_rfl, by omega, fun h => by omega⟩
  | succ k ih =>
    intro res hres
    simp only [RAMStmt.compileLoop_succ] at hres
    split_ifs at hres with hcond
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨s₁, c₁, q₁⟩, h₁, ⟨s₂, c₂, q₂⟩, h₂, hEq⟩
      subst hEq; dsimp only
      obtain ⟨hP₁, hB₁, hΦ₁, hc₁⟩ := hbody s _ hP hcond h₁
      obtain ⟨hP₂, hB₂, hΦ₂, hc₂, _⟩ := ih s₁ hP₁ _ h₂
      dsimp only at hP₁ hB₁ hΦ₁ hc₁ hP₂ hB₂ hΦ₂ hc₂
      refine ⟨hP₂, by omega, by omega, ?_, fun _ _ => by omega⟩
      have hmul : unitC * (Φ s - Φ s₁) + unitC * (Φ s₁ - Φ s₂) = unitC * (Φ s - Φ s₂) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    · have hEq : res = (s, cond.cost + 1, 0) := by
        simpa [OracleComp.support] using hres
      subst hEq; dsimp only
      exact ⟨hP, by simp, le_rfl, by omega, fun _ hc => absurd hc hcond⟩

/-! ### RAM Array and Register Layout for `generatorsFSProg` -/

/-- Array storing discovered generators `a₀, …, a_{t-1} ∈ Fin n`. -/
abbrev arrGen : ℕ := 12
/-- Indicator array: `arrInH[y] = 1` iff `y` lies in the currently spanned subgroup `H`. -/
abbrev arrInH : ℕ := 13
/-- Enumeration array listing the `M` elements of `H` at indices `0..M-1`. -/
abbrev arrHList : ℕ := 14
/-- Flattened `n × B` coordinate array: `arrCoord[y * B + j]` stores exponent of `a_j` in `y`. -/
abbrev arrCoord : ℕ := 15
/-- Scratch array storing powers `arrPow[r] = x^r` (`1 ≤ r < k`). -/
abbrev arrPow : ℕ := 16
/-- Flattened `B × B` triangular-relation buffer packed into `arrL` in Phase 3. -/
abbrev arrLFlat : ℕ := 17

/-- Register holding current subgroup size `M = |H|`. -/
abbrev regM : ℕ := 50
/-- Register holding discovered identity element `e ∈ Fin n`. -/
abbrev regId : ℕ := 51
/-- Register holding validity/budget status flag (`1` = ok, `0` = aborted/rejected). -/
abbrev regOk : ℕ := 52
/-- Register holding remaining Phase-2 query budget (initialized to `2 * n`). -/
abbrev regBudget : ℕ := 53
/-- Register holding coordinate stride `B = Nat.log 2 n + 1`. -/
abbrev regB : ℕ := 54
/-- Outer scan index register `x = 0..n-1`. -/
abbrev regX : ℕ := 55
/-- Outer scan limit register. -/
abbrev regXLim : ℕ := 56
/-- Current power register `cur = x^k` during order finding. -/
abbrev regCur : ℕ := 57
/-- Relative order register `k`. -/
abbrev regK : ℕ := 58
/-- Boolean hit flag during order finding. -/
abbrev regHit : ℕ := 59
/-- Coset exponent index register `r = 1..k-1`. -/
abbrev regPowIdx : ℕ := 60
/-- Saved subgroup size `oldM` before coset expansion. -/
abbrev regOldM : ℕ := 62
/-- Coset element index register `hIdx = 0..oldM-1`. -/
abbrev regHIdx : ℕ := 63
/-- Product scratch register `z = h * x^r`. -/
abbrev regZ : ℕ := 65
/-- Inner coordinate loop index register `j`. -/
abbrev regJ : ℕ := 66
/-- Inner coordinate loop limit register. -/
abbrev regJLim : ℕ := 67
/-- Scratch register for Phase 1 multiplication probe. -/
abbrev regTmp : ℕ := 68
/-- Flag recording whether a left identity for `0` was observed in Phase 1. -/
abbrev regFoundId : ℕ := 69

/-! ### Program Definition (`generatorsFSProg`) -/

/-- Phase 1 of `generatorsFSProg n`: zero `arrInH[0..n-1]`, probe `x * 0` for `x = 0..n-1` to
locate the identity `e`, initialize `H = {e}`, and set `regBudget := 2 * n`. -/
@[expose]
def genFSInitProg (n : ℕ) : RAMStmt :=
  let B := Nat.log 2 n + 1
  ramSeq
    [ .assign regN (.const n),
      .assign regB (.const B),
      .assign regT (.const 0),
      .assign regM (.const 1),
      .assign regOk (.const 1),
      .assign regBudget (.const (2 * n)),
      .assign regFoundId (.const 0),
      .assign regId (.const 0),
      forUpProg regX regXLim (.const n)
        (ramSeq
          [ .store arrInH (.reg regX) (.const 0),
            .oracleMul regTmp (.reg regX) (.const 0),
            .ite (.eq (.reg regTmp) (.const 0))
              (ramSeq [.assign regId (.reg regX), .assign regFoundId (.const 1)])
              .skip ]),
      .ite (.reg regFoundId)
        (ramSeq
          [ .store arrInH (.reg regId) (.const 1),
            .store arrHList (.const 0) (.reg regId),
            forUpProg regJ regJLim (.const B)
              (.store arrCoord (.add (.mul (.reg regId) (.const B)) (.reg regJ)) (.const 0)) ])
        (.assign regOk (.const 0)) ]

/-- Order-finding loop body inside Phase 2 (`genFSStepProg n`). -/
@[expose]
def genFSOrderBody : RAMStmt :=
  .ite (.lt (.const 0) (.reg regBudget))
    (ramSeq
      [ .assign regBudget (.sub (.reg regBudget) (.const 1)),
        .oracleMul regCur (.reg regCur) (.reg regX),
        .assign regK (.add (.reg regK) (.const 1)),
        .ite (.load arrInH (.reg regCur))
          (.assign regHit (.const 1))
          (.store arrPow (.reg regK) (.reg regCur)) ])
    (.assign regOk (.const 0))

/-- Inner coset-expansion loop body inside Phase 2 (`genFSStepProg n`). -/
@[expose]
def genFSCosetInnerBody (n : ℕ) : RAMStmt :=
  let B := Nat.log 2 n + 1
  .ite (.lt (.const 0) (.reg regBudget))
    (ramSeq
      [ .assign regBudget (.sub (.reg regBudget) (.const 1)),
        .oracleMul regZ (.load arrHList (.reg regHIdx)) (.load arrPow (.reg regPowIdx)),
        .ite (.mul (.eq (.load arrInH (.reg regZ)) (.const 0)) (.lt (.reg regM) (.const n)))
          (ramSeq
            [ .store arrInH (.reg regZ) (.const 1),
              .store arrHList (.reg regM) (.reg regZ),
              forUpProg regJ regJLim (.const B)
                (.store arrCoord (.add (.mul (.reg regZ) (.const B)) (.reg regJ))
                  (.load arrCoord
                    (.add (.mul (.load arrHList (.reg regHIdx)) (.const B)) (.reg regJ)))),
              .store arrCoord (.add (.mul (.reg regZ) (.const B)) (.reg regT)) (.reg regPowIdx),
              .assign regM (.add (.reg regM) (.const 1)) ])
          (.assign regOk (.const 0)),
        .assign regHIdx (.add (.reg regHIdx) (.const 1)) ])
    (.assign regOk (.const 0))

/-- One outer iteration of Phase 2 (`x = regX`). -/
@[expose]
def genFSStepProg (n : ℕ) : RAMStmt :=
  let B := Nat.log 2 n + 1
  .ite (.mul (.reg regOk) (.eq (.load arrInH (.reg regX)) (.const 0)))
    (.ite (.lt (.reg regT) (.const B))
      (ramSeq
        [ .assign regCur (.reg regX),
          .assign regK (.const 1),
          .assign regHit (.const 0),
          .store arrPow (.const 1) (.reg regX),
          .whileBound (.const n) (.mul (.reg regOk) (.eq (.reg regHit) (.const 0)))
            genFSOrderBody,
          .ite (.mul (.reg regOk)
                (.mul (.reg regHit)
                  (.mul (.lt (.const 1) (.reg regK)) (.lt (.const 0) (.reg regM)))))
            (ramSeq
              [ .store arrGen (.reg regT) (.reg regX),
                .store arrK (.reg regT) (.reg regK),
                forUpProg regJ regJLim (.reg regT)
                  (.store arrLFlat (.add (.mul (.reg regT) (.const B)) (.reg regJ))
                    (.load arrCoord (.add (.mul (.reg regCur) (.const B)) (.reg regJ)))),
                .assign regOldM (.reg regM),
                .assign regPowIdx (.const 1),
                .whileBound (.const n) (.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK)))
                  (ramSeq
                    [ .assign regHIdx (.const 0),
                      .whileBound (.const n) (.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM)))
                        (genFSCosetInnerBody n),
                      .assign regPowIdx (.add (.reg regPowIdx) (.const 1)) ]),
                .assign regT (.add (.reg regT) (.const 1)) ])
            (.assign regOk (.const 0)) ])
      (.assign regOk (.const 0)))
    .skip

/-- Phase 2 of `generatorsFSProg n`: sweep `x = 0..n-1` extending `H` by cosets. -/
@[expose]
def genFSMainProg (n : ℕ) : RAMStmt :=
  forUpProg regX regXLim (.const n) (genFSStepProg n)

/-- Phase 3 of `generatorsFSProg n`: verify `regOk ≠ 0 ∧ regM = n ∧ regT ≤ B` and pack
`arrLFlat` into `arrL[i * t + j]` (`0` for `i ≤ j`) satisfying `RAMHasKL K L`. -/
@[expose]
def genFSPackProg (n : ℕ) : RAMStmt :=
  let B := Nat.log 2 n + 1
  .ite (.mul (.reg regOk) (.mul (.eq (.reg regM) (.const n)) (.lt (.reg regT) (.const (B + 1)))))
    (forUpProg regX regXLim (.reg regT)
      (forUpProg regJ regJLim (.reg regT)
        (.ite (.lt (.reg regJ) (.reg regX))
          (.store arrL (.add (.mul (.reg regX) (.reg regT)) (.reg regJ))
            (.load arrLFlat (.add (.mul (.reg regX) (.const B)) (.reg regJ))))
          (.store arrL (.add (.mul (.reg regX) (.reg regT)) (.reg regJ)) (.const 0)))))
    (.assign regOk (.const 0))

/-- Phase 3 `genFSPackProg n` is a pure (oracle-free, deterministic) `RAMStmt`. -/
theorem genFSPackProg_isPure (n : ℕ) : (genFSPackProg n).IsPure :=
  ⟨forUpProg_isPure (forUpProg_isPure ⟨trivial, trivial⟩), trivial⟩

/-- **Deterministic FS-model algorithm `Generators`** (`Lemma \ref{AlgGabelian21}`,
`main.tex:206-218`): discovers generators `A = {a₀, …, a_{t-1}}` in `arrGen`, orders `K` in
`arrK`, and triangular relations `L` in `arrL` (`RAMHasKL K L`) in `O(n log n)` worst-case RAM
steps and at most `3 * n` Cayley-table queries across all inputs. -/
def generatorsFSProg (n : ℕ) : RAMStmt :=
  ramSeq [genFSInitProg n, genFSMainProg n, genFSPackProg n]

/-- Definitional expansion of `generatorsFSProg` into its three phases. -/
theorem generatorsFSProg_eq (n : ℕ) :
    generatorsFSProg n = ramSeq [genFSInitProg n, genFSMainProg n, genFSPackProg n] := by rfl

/-- Characterization of `genFSInitProg`. -/
theorem genFSInitProg_eq (n : ℕ) :
    genFSInitProg n =
      let B := Nat.log 2 n + 1
      ramSeq [.assign regN (.const n), .assign regB (.const B), .assign regT (.const 0),
        .assign regM (.const 1), .assign regOk (.const 1), .assign regBudget (.const (2 * n)),
        .assign regFoundId (.const 0), .assign regId (.const 0),
        forUpProg regX regXLim (.const n) (ramSeq [.store arrInH (.reg regX) (.const 0),
          .oracleMul regTmp (.reg regX) (.const 0), .ite (.eq (.reg regTmp) (.const 0))
            (ramSeq [.assign regId (.reg regX), .assign regFoundId (.const 1)]) .skip]),
        .ite (.reg regFoundId) (ramSeq [.store arrInH (.reg regId) (.const 1),
          .store arrHList (.const 0) (.reg regId), forUpProg regJ regJLim (.const B)
            (.store arrCoord (.add (.mul (.reg regId) (.const B)) (.reg regJ)) (.const 0))])
          (.assign regOk (.const 0))] := rfl

/-- Characterization of `genFSOrderBody`. -/
theorem genFSOrderBody_eq :
    genFSOrderBody =
      .ite (.lt (.const 0) (.reg regBudget))
        (ramSeq [.assign regBudget (.sub (.reg regBudget) (.const 1)),
          .oracleMul regCur (.reg regCur) (.reg regX), .assign regK (.add (.reg regK) (.const 1)),
          .ite (.load arrInH (.reg regCur)) (.assign regHit (.const 1))
            (.store arrPow (.reg regK) (.reg regCur))])
        (.assign regOk (.const 0)) := rfl

/-- Characterization of `genFSCosetInnerBody`. -/
theorem genFSCosetInnerBody_eq (n : ℕ) :
    genFSCosetInnerBody n =
      let B := Nat.log 2 n + 1
      .ite (.lt (.const 0) (.reg regBudget)) (ramSeq
        [.assign regBudget (.sub (.reg regBudget) (.const 1)),
          .oracleMul regZ (.load arrHList (.reg regHIdx)) (.load arrPow (.reg regPowIdx)),
          .ite (.mul (.eq (.load arrInH (.reg regZ)) (.const 0)) (.lt (.reg regM) (.const n)))
            (ramSeq [.store arrInH (.reg regZ) (.const 1), .store arrHList (.reg regM) (.reg regZ),
              forUpProg regJ regJLim (.const B)
                (.store arrCoord (.add (.mul (.reg regZ) (.const B)) (.reg regJ)) (.load arrCoord
                  (.add (.mul (.load arrHList (.reg regHIdx)) (.const B)) (.reg regJ)))),
              .store arrCoord (.add (.mul (.reg regZ) (.const B)) (.reg regT)) (.reg regPowIdx),
              .assign regM (.add (.reg regM) (.const 1))]) (.assign regOk (.const 0)),
          .assign regHIdx (.add (.reg regHIdx) (.const 1))]) (.assign regOk (.const 0)) := rfl

/-- Characterization of `genFSStepProg`. -/
theorem genFSStepProg_eq (n : ℕ) :
    genFSStepProg n =
      let B := Nat.log 2 n + 1
      .ite (.mul (.reg regOk) (.eq (.load arrInH (.reg regX)) (.const 0)))
        (.ite (.lt (.reg regT) (.const B)) (ramSeq [.assign regCur (.reg regX),
          .assign regK (.const 1), .assign regHit (.const 0), .store arrPow (.const 1) (.reg regX),
          .whileBound (.const n) (.mul (.reg regOk) (.eq (.reg regHit) (.const 0))) genFSOrderBody,
          .ite (.mul (.reg regOk) (.mul (.reg regHit) (.mul (.lt (.const 1) (.reg regK))
            (.lt (.const 0) (.reg regM))))) (ramSeq [.store arrGen (.reg regT) (.reg regX),
            .store arrK (.reg regT) (.reg regK), forUpProg regJ regJLim (.reg regT)
              (.store arrLFlat (.add (.mul (.reg regT) (.const B)) (.reg regJ))
                (.load arrCoord (.add (.mul (.reg regCur) (.const B)) (.reg regJ)))),
            .assign regOldM (.reg regM), .assign regPowIdx (.const 1),
            .whileBound (.const n) (.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK)))
              (ramSeq [.assign regHIdx (.const 0), .whileBound (.const n) (.mul (.reg regOk)
                (.lt (.reg regHIdx) (.reg regOldM))) (genFSCosetInnerBody n),
                .assign regPowIdx (.add (.reg regPowIdx) (.const 1))]),
            .assign regT (.add (.reg regT) (.const 1))]) (.assign regOk (.const 0))])
          (.assign regOk (.const 0))) .skip := rfl

/-- Characterization of `genFSMainProg`. -/
theorem genFSMainProg_eq (n : ℕ) :
    genFSMainProg n = forUpProg regX regXLim (.const n) (genFSStepProg n) := rfl

/-- Characterization of `genFSPackProg`. -/
theorem genFSPackProg_eq (n : ℕ) :
    genFSPackProg n =
      let B := Nat.log 2 n + 1
      .ite (.mul (.reg regOk) (.mul (.eq (.reg regM) (.const n)) (.lt (.reg regT) (.const (B +
        1)))))
        (forUpProg regX regXLim (.reg regT) (forUpProg regJ regJLim (.reg regT)
          (.ite (.lt (.reg regJ) (.reg regX))
            (.store arrL (.add (.mul (.reg regX) (.reg regT)) (.reg regJ))
              (.load arrLFlat (.add (.mul (.reg regX) (.const B)) (.reg regJ))))
            (.store arrL (.add (.mul (.reg regX) (.reg regT)) (.reg regJ)) (.const 0)))))
        (.assign regOk (.const 0)) := rfl

/-- `generatorsFSProg n` is a deterministic FS-model RAM program (no `.rand` / `.oracleSample`). -/
theorem generatorsFSProg_isDetFS (n : ℕ) : (generatorsFSProg n).IsDetFS := by
  simp [generatorsFSProg, genFSInitProg, genFSMainProg, genFSPackProg, genFSStepProg,
    genFSOrderBody, genFSCosetInnerBody, forUpProg_eq, ramSeq_cons_cons, ramSeq_singleton,
    RAMStmt.IsDetFS]

/-! ### Universal Support Bounds (All Oracle Responses) -/

private def genPot (s : RAMState) : ℕ :=
  s.regs regBudget + if s.regs regOk ≠ 0 then 1 else 0

private theorem genPot_le_of_setOk_zero (s : RAMState) :
    genPot (s.setReg regOk 0) ≤ genPot s := by
  simp [genPot]

private theorem genFSInitProg_support_bounds {n : ℕ} [NeZero n] (s₀ : RAMState) :
    ∀ res ∈ (genFSInitProg n |>.compileFS n s₀).support,
      res.1.regs regBudget = 2 * n ∧
      res.2.2 ≤ n ∧
      res.2.1 ≤ 40 * n + 20 * (Nat.log 2 n + 1) + 60 := by
  set B := Nat.log 2 n + 1
  let initBody : RAMStmt := ramSeq
    [ .store arrInH (.reg regX) (.const 0),
      .oracleMul regTmp (.reg regX) (.const 0),
      .ite (.eq (.reg regTmp) (.const 0))
        (ramSeq [.assign regId (.reg regX), .assign regFoundId (.const 1)])
        .skip ]
  let tailProg : RAMStmt :=
    .ite (.reg regFoundId)
      (ramSeq
        [ .store arrInH (.reg regId) (.const 1),
          .store arrHList (.const 0) (.reg regId),
          forUpProg regJ regJLim (.const B)
            (.store arrCoord (.add (.mul (.reg regId) (.const B)) (.reg regJ)) (.const 0)) ])
      (.assign regOk (.const 0))
  have htail_pure : tailProg.IsPure :=
    ⟨ramSeq_isPure fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · trivial
      · trivial
      · exact forUpProg_isPure trivial, trivial⟩
  have htail_spec : ∀ s : RAMState,
      (tailProg.execPure s).1.regs regBudget = s.regs regBudget ∧
      (tailProg.execPure s).2 ≤ 20 * B + 25 := by
    intro s
    simp only [tailProg, RAMStmt.execPure_assign, RAMStmt.execPure_ite]
    split_ifs
    · simp only [ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_store,
        RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const,
        RAMExpr.cost_reg]
      rw [RAMState.setArr_regs]
      set s1 := (s.setArr arrInH (s.regs regId) 1).setArr arrHList 0 (s.regs regId)
      have hcp := forUpProg_spec (by decide : regJ ≠ regJLim) (.const B)
        (.store arrCoord (.add (.mul (.reg regId) (.const B)) (.reg regJ)) (.const 0)) s1
        (fun _ u => u.regs regBudget = s.regs regBudget) 12 (by simp [s1])
        (fun _ u _ hJ hJL hBu =>
          ⟨by simp [hJ], by simp [hJL],
           by simp [hBu], by simp⟩)
      have hinv := hcp.2.2.1; have hc := hcp.2.2.2
      simp only [RAMExpr.eval_const, RAMExpr.cost_const] at hinv hc
      exact ⟨hinv, by omega⟩
    · simp only [RAMExpr.eval_const, RAMExpr.cost_const, RAMExpr.cost_reg]
      exact ⟨by simp, by omega⟩
  have hbody_sup : ∀ s res, res ∈ (initBody.compileFS n s).support →
      res.1.regs regBudget = s.regs regBudget ∧ res.2.2 = 1 ∧ res.2.1 ≤ 20 := by
    intro s ⟨sf, cf, qf⟩ hres
    simp only [initBody, ramSeq_cons_cons, ramSeq_singleton] at hres
    obtain ⟨s₁, c₁, q₁, c₂, q₂, h₁, h₂, rfl, rfl⟩ := mem_support_compileFS_seq hres
    obtain ⟨rfl, rfl, rfl⟩ := mem_support_compileFS_store h₁
    obtain ⟨s₃, c₃, q₃, c₄, q₄, h₃, h₄, rfl, rfl⟩ := mem_support_compileFS_seq h₂
    obtain ⟨ans, rfl, rfl, rfl⟩ := mem_support_compileFS_oracleMul h₃
    rcases mem_support_compileFS_ite h₄ with ⟨_, ct, h₅, rfl⟩ | ⟨_, ct, h₅, rfl⟩
    · obtain ⟨s₆, c₆, q₆, c₇, q₇, h₆, h₇, rfl, rfl⟩ := mem_support_compileFS_seq h₅
      obtain ⟨rfl, rfl, rfl⟩ := mem_support_compileFS_assign h₆
      obtain ⟨rfl, rfl, rfl⟩ := mem_support_compileFS_assign h₇
      exact ⟨by simp, rfl, by simp⟩
    · obtain ⟨rfl, rfl, rfl⟩ := mem_support_compileFS_skip h₅
      exact ⟨by simp, rfl, by simp⟩
  have hloop_sup : ∀ (k : ℕ) (s : RAMState) res,
      res ∈ (RAMStmt.compileLoop
        (fun st => (RAMStmt.seq initBody (.assign regX (.add (.reg regX) (.const 1)))).compileFS
          n st)
        (.lt (.reg regX) (.reg regXLim)) k s).support →
      res.1.regs regBudget = s.regs regBudget ∧ res.2.2 ≤ k ∧ res.2.1 ≤ 35 * k + 5 := by
    intro k
    induction k with
    | zero =>
      intro s res hres
      have hEq : res = (s, 1, 0) := by
        simpa [RAMStmt.compileLoop_zero, OracleComp.support] using hres
      subst hEq; dsimp only; exact ⟨rfl, by omega, by omega⟩
    | succ k ih =>
      intro s res hres
      simp only [RAMStmt.compileLoop_succ] at hres
      split_ifs at hres
      · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
        rcases hres with ⟨⟨s1, c1, q1⟩, hstep, ⟨s2, c2, q2⟩, htail, rfl⟩
        obtain ⟨sa, ca, qa, cb, qb, ha, hb, rfl, rfl⟩ := mem_support_compileFS_seq hstep
        obtain ⟨hs1, rfl, rfl⟩ := mem_support_compileFS_assign hb
        obtain ⟨hBa, hqa, hca⟩ := hbody_sup s (sa, ca, qa) ha
        dsimp only at hBa hqa hca
        obtain ⟨hB2, hq2, hc2⟩ := ih s1 (s2, c2, q2) htail
        dsimp only at hB2 hq2 hc2 ⊢
        refine ⟨by rw [hB2, hs1]; simp [hBa], by omega, ?_⟩
        simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add,
          RAMExpr.cost_lt] at *; omega
      · have hEq : res = (s, (RAMExpr.lt (.reg regX) (.reg regXLim)).cost + 1, 0) := by
          simpa [OracleComp.support] using hres
        subst hEq; dsimp only
        refine ⟨rfl, by omega, ?_⟩
        simp only [RAMExpr.cost_reg, RAMExpr.cost_lt]; omega
  intro ⟨sf, cf, qf⟩ hres
  unfold genFSInitProg at hres
  simp only [ramSeq_cons_cons, ramSeq_singleton] at hres
  obtain ⟨s₁, c₁, q₁, c₂, q₂, h₁, h₂, rfl, rfl⟩ := mem_support_compileFS_seq hres
  obtain ⟨hs1, rfl, rfl⟩ := mem_support_compileFS_assign h₁
  obtain ⟨s₃, c₃, q₃, c₄, q₄, h₃, h₄, rfl, rfl⟩ := mem_support_compileFS_seq h₂
  obtain ⟨hs3, rfl, rfl⟩ := mem_support_compileFS_assign h₃
  obtain ⟨s₅, c₅, q₅, c₆, q₆, h₅, h₆, rfl, rfl⟩ := mem_support_compileFS_seq h₄
  obtain ⟨hs5, rfl, rfl⟩ := mem_support_compileFS_assign h₅
  obtain ⟨s₇, c₇, q₇, c₈, q₈, h₇, h₈, rfl, rfl⟩ := mem_support_compileFS_seq h₆
  obtain ⟨hs7, rfl, rfl⟩ := mem_support_compileFS_assign h₇
  obtain ⟨s₉, c₉, q₉, c₁₀, q₁₀, h₉, h₁₀, rfl, rfl⟩ := mem_support_compileFS_seq h₈
  obtain ⟨hs9, rfl, rfl⟩ := mem_support_compileFS_assign h₉
  obtain ⟨s₁₁, c₁₁, q₁₁, c₁₂, q₁₂, h₁₁, h₁₂, rfl, rfl⟩ := mem_support_compileFS_seq h₁₀
  obtain ⟨hs11, rfl, rfl⟩ := mem_support_compileFS_assign h₁₁
  obtain ⟨s₁₃, c₁₃, q₁₃, c₁₄, q₁₄, h₁₃, h₁₄, rfl, rfl⟩ := mem_support_compileFS_seq h₁₂
  obtain ⟨hs13, rfl, rfl⟩ := mem_support_compileFS_assign h₁₃
  obtain ⟨s₁₅, c₁₅, q₁₅, c₁₆, q₁₆, h₁₅, h₁₆, rfl, rfl⟩ := mem_support_compileFS_seq h₁₄
  obtain ⟨hs15, rfl, rfl⟩ := mem_support_compileFS_assign h₁₅
  obtain ⟨sL, cL, qL, cT, qT, hL, hT, rfl, rfl⟩ := mem_support_compileFS_seq h₁₆
  simp only [forUpProg_eq] at hL
  obtain ⟨sa, ca, qa, cb, qb, ha, hb, rfl, rfl⟩ := mem_support_compileFS_seq hL
  obtain ⟨hsa, rfl, rfl⟩ := mem_support_compileFS_assign ha
  obtain ⟨sc, cc, qc, cd, qd, hc, hd, rfl, rfl⟩ := mem_support_compileFS_seq hb
  obtain ⟨hsc, rfl, rfl⟩ := mem_support_compileFS_assign hc
  obtain ⟨ce, he, rfl⟩ := mem_support_compileFS_whileBound hd
  have hsc_bud : sc.regs regBudget = 2 * n := by
    simp [hsc, hsa, hs15, hs13, hs11]
  have hsc_lim : sc.regs regXLim = n := by
    simp [hsc, hsa]
  obtain ⟨hBl, hql, hcl⟩ :=
    hloop_sup n sc (sL, ce, qd) (by simpa [hsc_lim, initBody, ramSeq_cons_cons,
      ramSeq_singleton] using he)
  dsimp only at hBl hql hcl
  obtain ⟨hsf, hcT, rfl⟩ := mem_support_compileFS_pure htail_pure hT
  obtain ⟨hBt, hct⟩ := htail_spec sL
  dsimp only
  refine ⟨by rw [hsf, hBt, hBl, hsc_bud], by omega, ?_⟩
  simp only [RAMExpr.cost_const, RAMExpr.cost_reg] at *; omega

private theorem genFSOrderBody_support {n : ℕ} [NeZero n] (s : RAMState) (res : RAMState × ℕ × ℕ)
    (hcond : (RAMExpr.mul (.reg regOk) (.eq (.reg regHit) (.const 0))).eval s ≠ 0)
    (hres : res ∈ (genFSOrderBody.compileFS n s).support) :
    res.1.regs regT = s.regs regT ∧
    res.1.regs regX = s.regs regX ∧
    res.1.regs regXLim = s.regs regXLim ∧
    res.1.regs regM = s.regs regM ∧
    res.2.2 + res.1.regs regBudget ≤ s.regs regBudget ∧
    genPot res.1 + 1 ≤ genPot s ∧
    res.2.1 + (RAMExpr.mul (.reg regOk) (.eq (.reg regHit) (.const 0))).cost ≤
      40 * (genPot s - genPot res.1) := by
  rcases res with ⟨sf, cf, qf⟩
  have hok : s.regs regOk ≠ 0 := by
    simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_mul,
      RAMExpr.eval_eq] at hcond; intro h0; simp [h0] at hcond
  unfold genFSOrderBody at hres
  rcases mem_support_compileFS_ite hres with ⟨hbud, ct, hr, rfl⟩ | ⟨_, ct, hr, rfl⟩
  · have hpos : 0 < s.regs regBudget := by
      by_contra h; simp [h] at hbud
    simp only [ramSeq_cons_cons, ramSeq_singleton] at hr
    obtain ⟨s₁, c₁, q₁, c₂, q₂, h₁, h₂, rfl, rfl⟩ := mem_support_compileFS_seq hr
    obtain ⟨hs1, rfl, rfl⟩ := mem_support_compileFS_assign h₁
    obtain ⟨s₃, c₃, q₃, c₄, q₄, h₃, h₄, rfl, rfl⟩ := mem_support_compileFS_seq h₂
    obtain ⟨ans, hs3, rfl, rfl⟩ := mem_support_compileFS_oracleMul h₃
    obtain ⟨s₅, c₅, q₅, c₆, q₆, h₅, h₆, rfl, rfl⟩ := mem_support_compileFS_seq h₄
    obtain ⟨hs5, rfl, rfl⟩ := mem_support_compileFS_assign h₅
    have hs5_regs : ∀ r, r ≠ regK → r ≠ regCur → r ≠ regBudget → s₅.regs r = s.regs r := by
      intro r hrK hrC hrB; simp [hs5, hs3, hs1, hrK, hrC, hrB]
    have hs5_bud : s₅.regs regBudget = s.regs regBudget - 1 := by
      simp [hs5, hs3, hs1]
    rcases mem_support_compileFS_ite h₆ with ⟨_, c₇, h₇, rfl⟩ | ⟨_, c₇, h₇, rfl⟩
    · obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_assign h₇
      have hpot : genPot sf + 1 = genPot s := by
        simp [genPot, hsf, hs5_bud, hs5_regs regOk (by decide) (by decide) (by decide), hok]; omega
      dsimp only
      refine ⟨by simp [hsf, hs5_regs regT (by decide) (by decide) (by decide)],
        by simp [hsf, hs5_regs regX (by decide) (by decide) (by decide)],
        by simp [hsf, hs5_regs regXLim (by decide) (by decide) (by decide)],
        by simp [hsf, hs5_regs regM (by decide) (by decide) (by decide)],
        by simp [hsf, hs5_bud]; omega, by omega, ?_⟩
      simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
        RAMExpr.cost_sub, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt]; omega
    · obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_store h₇
      have hpot : genPot sf + 1 = genPot s := by
        simp [genPot, hsf, hs5_bud, hs5_regs regOk (by decide) (by decide) (by decide), hok]; omega
      dsimp only
      refine ⟨by simp [hsf, hs5_regs regT (by decide) (by decide) (by decide)],
        by simp [hsf, hs5_regs regX (by decide) (by decide) (by decide)],
        by simp [hsf, hs5_regs regXLim (by decide) (by decide) (by decide)],
        by simp [hsf, hs5_regs regM (by decide) (by decide) (by decide)],
        by simp [hsf, hs5_bud]; omega, by omega, ?_⟩
      simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
        RAMExpr.cost_sub, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt]; omega
  · obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_assign hr
    have hpot : genPot sf + 1 = genPot s := by simp [genPot, hsf, hok]
    dsimp only
    refine ⟨by simp [hsf], by simp [hsf], by simp [hsf], by simp [hsf], by simp [hsf], by omega, ?_⟩
    simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mul, RAMExpr.cost_eq,
      RAMExpr.cost_lt]; omega

private theorem genFSCosetInnerBody_support {n : ℕ} [NeZero n] (s : RAMState)
    (res : RAMState × ℕ × ℕ)
    (hcond : (RAMExpr.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM))).eval s ≠ 0)
    (hres : res ∈ ((genFSCosetInnerBody n).compileFS n s).support) :
    res.1.regs regT = s.regs regT ∧
    res.1.regs regX = s.regs regX ∧
    res.1.regs regXLim = s.regs regXLim ∧
    res.1.regs regK = s.regs regK ∧
    res.1.regs regOldM = s.regs regOldM ∧
    res.1.regs regPowIdx = s.regs regPowIdx ∧
    res.2.2 + res.1.regs regBudget ≤ s.regs regBudget ∧
    genPot res.1 + 1 ≤ genPot s ∧
    res.2.1 + (RAMExpr.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM))).cost ≤
      (40 * (Nat.log 2 n + 1) + 100) * (genPot s - genPot res.1) := by
  rcases res with ⟨sf, cf, qf⟩
  set B := Nat.log 2 n + 1
  have hok : s.regs regOk ≠ 0 := by
    simp only [RAMExpr.eval_reg, RAMExpr.eval_mul,
      RAMExpr.eval_lt] at hcond; intro h0; simp [h0] at hcond
  unfold genFSCosetInnerBody at hres
  rcases mem_support_compileFS_ite hres with ⟨hbud, ct, hr, rfl⟩ | ⟨_, ct, hr, rfl⟩
  · have hpos : 0 < s.regs regBudget := by
      by_contra h; simp [h] at hbud
    simp only [ramSeq_cons_cons, ramSeq_singleton] at hr
    obtain ⟨s₁, c₁, q₁, c₂, q₂, h₁, h₂, rfl, rfl⟩ := mem_support_compileFS_seq hr
    obtain ⟨hs1, rfl, rfl⟩ := mem_support_compileFS_assign h₁
    obtain ⟨s₃, c₃, q₃, c₄, q₄, h₃, h₄, rfl, rfl⟩ := mem_support_compileFS_seq h₂
    obtain ⟨ans, hs3, rfl, rfl⟩ := mem_support_compileFS_oracleMul h₃
    obtain ⟨s₅, c₅, q₅, c₆, q₆, h₅, h₆, rfl, rfl⟩ := mem_support_compileFS_seq h₄
    obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_assign h₆
    have hs3_regs : ∀ r, r ≠ regZ → r ≠ regBudget → s₃.regs r = s.regs r := by
      intro r hrZ hrB; simp [hs3, hs1, hrZ, hrB]
    have hs3_bud : s₃.regs regBudget = s.regs regBudget - 1 := by
      simp [hs3, hs1]
    rcases mem_support_compileFS_ite h₅ with ⟨_, cb, hb, rfl⟩ | ⟨_, cb, hb, rfl⟩
    · let cp := forUpProg regJ regJLim (.const B)
        (.store arrCoord (.add (.mul (.reg regZ) (.const B)) (.reg regJ))
          (.load arrCoord (.add (.mul (.load arrHList (.reg regHIdx)) (.const B)) (.reg regJ))))
      have hcp_pure : cp.IsPure := forUpProg_isPure trivial
      obtain ⟨u₁, cu₁, qu₁, cu₂, qu₂, hu₁, hu₂, rfl, rfl⟩ := mem_support_compileFS_seq hb
      obtain ⟨hu1, rfl, rfl⟩ := mem_support_compileFS_store hu₁
      obtain ⟨u₃, cu₃, qu₃, cu₄, qu₄, hu₃, hu₄, rfl, rfl⟩ := mem_support_compileFS_seq hu₂
      obtain ⟨hu3, rfl, rfl⟩ := mem_support_compileFS_store hu₃
      obtain ⟨u₅, cu₅, qu₅, cu₆, qu₆, hu₅, hu₆, rfl, rfl⟩ := mem_support_compileFS_seq hu₄
      obtain ⟨hu5_s, hu5_c, rfl⟩ := mem_support_compileFS_pure hcp_pure hu₅
      obtain ⟨u₇, cu₇, qu₇, cu₈, qu₈, hu₇, hu₈, rfl, rfl⟩ := mem_support_compileFS_seq hu₆
      obtain ⟨hu7, rfl, rfl⟩ := mem_support_compileFS_store hu₇
      obtain ⟨hs5, rfl, rfl⟩ := mem_support_compileFS_assign hu₈
      have hcpS := forUpProg_spec (by decide : regJ ≠ regJLim) (.const B)
        (.store arrCoord (.add (.mul (.reg regZ) (.const B)) (.reg regJ))
          (.load arrCoord (.add (.mul (.load arrHList (.reg regHIdx)) (.const B)) (.reg regJ))))
        u₃ (fun _ u => ∀ r, r ≠ regJ → r ≠ regJLim → u.regs r = u₃.regs r) 20
        (fun r h1 h2 => by simp [h1, h2])
        (fun _ u _ hJ hJL hreg =>
          ⟨by simp [hJ], by simp [hJL],
           fun r h1 h2 => by simp [h1, hreg r h1 h2],
           by simp⟩)
      have hreg_u5 : ∀ r, r ≠ regJ → r ≠ regJLim → u₅.regs r = s₃.regs r := by
        intro r h1 h2; rw [hu5_s, hcpS.2.2.1 r h1 h2]; simp [hu3, hu1]
      have hcu5 : cu₅ ≤ 1 + 6 + B * (20 + 7) := by
        rw [hu5_c]; simpa [cp] using hcpS.2.2.2
      have hreg_sf : ∀ r, (r ≠ regHIdx ∧ r ≠ regM ∧ r ≠ regJ ∧ r ≠ regJLim) →
          sf.regs r = s₃.regs r := by
        intro r ⟨h1, h2, h3, h4⟩
        simp only [hsf, RAMState.setReg_regs_ne _ h1, hs5, RAMState.setReg_regs_ne _ h2, hu7,
          RAMState.setArr_regs, hreg_u5 r h3 h4]
      have hpot : genPot sf + 1 = genPot s := by
        simp only [genPot, hreg_sf regBudget (by decide), hreg_sf regOk (by decide),
          hs3_bud, hs3_regs regOk (by decide) (by decide), hok, ne_eq, not_false_eq_true,
          ↓reduceIte]
        omega
      dsimp only
      refine ⟨by rw [hreg_sf regT (by decide), hs3_regs regT (by decide) (by decide)],
        by rw [hreg_sf regX (by decide), hs3_regs regX (by decide) (by decide)],
        by rw [hreg_sf regXLim (by decide), hs3_regs regXLim (by decide) (by decide)],
        by rw [hreg_sf regK (by decide), hs3_regs regK (by decide) (by decide)],
        by rw [hreg_sf regOldM (by decide), hs3_regs regOldM (by decide) (by decide)],
        by rw [hreg_sf regPowIdx (by decide), hs3_regs regPowIdx (by decide) (by decide)],
        by rw [hreg_sf regBudget (by decide), hs3_bud]; omega,
        by omega, ?_⟩
      simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
        RAMExpr.cost_sub, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt]; rw [show genPot s -
          genPot sf = 1 by omega]; omega
    · obtain ⟨hs5, rfl, rfl⟩ := mem_support_compileFS_assign hb
      have hreg_sf : ∀ r, r ≠ regHIdx → r ≠ regOk → sf.regs r = s₃.regs r := by
        intro r h1 h2; simp [hsf, hs5, h1, h2]
      have hpot : genPot sf + 2 = genPot s := by
        simp [genPot, hsf, hs5, hs3_bud, hok]; omega
      dsimp only
      refine ⟨by rw [hreg_sf regT (by decide) (by decide), hs3_regs regT (by decide) (by decide)],
        by rw [hreg_sf regX (by decide) (by decide), hs3_regs regX (by decide) (by decide)],
        by rw [hreg_sf regXLim (by decide) (by decide), hs3_regs regXLim (by decide) (by decide)],
        by rw [hreg_sf regK (by decide) (by decide), hs3_regs regK (by decide) (by decide)],
        by rw [hreg_sf regOldM (by decide) (by decide), hs3_regs regOldM (by decide) (by decide)],
        by rw [hreg_sf regPowIdx (by decide) (by decide),
          hs3_regs regPowIdx (by decide) (by decide)],
        by rw [hreg_sf regBudget (by decide) (by decide), hs3_bud]; omega,
        by omega, ?_⟩
      have hge1 : 1 ≤ genPot s - genPot sf := by omega
      have hmul : 40 * B + 100 ≤ (40 * B + 100) * (genPot s - genPot sf) :=
        Nat.le_mul_of_pos_right _ hge1
      simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
        RAMExpr.cost_sub, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt]; omega
  · obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_assign hr
    have hpot : genPot sf + 1 = genPot s := by simp [genPot, hsf, hok]
    dsimp only
    refine ⟨by simp [hsf], by simp [hsf], by simp [hsf], by simp [hsf], by simp [hsf],
      by simp [hsf], by simp [hsf], by omega, ?_⟩
    simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mul,
      RAMExpr.cost_lt]; rw [show genPot s - genPot sf = 1 by omega]; omega

private theorem genFSCosetOuterBody_support {n : ℕ} [NeZero n] (u : RAMState)
    (res : RAMState × ℕ × ℕ) (hOMu : 0 < u.regs regOldM)
    (hcu : (RAMExpr.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK))).eval u ≠ 0)
    (hr : res ∈ ((ramSeq
      [.assign regHIdx (.const 0),
        .whileBound (.const n) (.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM)))
          (genFSCosetInnerBody n),
        .assign regPowIdx (.add (.reg regPowIdx) (.const 1))]).compileFS n u).support) :
    res.1.regs regT = u.regs regT ∧
    res.1.regs regX = u.regs regX ∧
    res.1.regs regXLim = u.regs regXLim ∧
    0 < res.1.regs regOldM ∧
    res.2.2 + res.1.regs regBudget ≤ u.regs regBudget ∧
    genPot res.1 + 1 ≤ genPot u ∧
    res.2.1 + (RAMExpr.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK))).cost ≤
      (40 * (Nat.log 2 n + 1) + 140) * (genPot u - genPot res.1) := by
  rcases res with ⟨vfin, cfin, qfin⟩
  set B := Nat.log 2 n + 1
  have hoku : u.regs regOk ≠ 0 := by
    simp only [RAMExpr.eval_reg, RAMExpr.eval_mul,
      RAMExpr.eval_lt] at hcu; intro h0; simp [h0] at hcu
  simp only [ramSeq_cons_cons, ramSeq_singleton] at hr
  obtain ⟨v₁, cv₁, qv₁, cv₂, qv₂, hv₁, hv₂, rfl, rfl⟩ := mem_support_compileFS_seq hr
  obtain ⟨hv1, rfl, rfl⟩ := mem_support_compileFS_assign hv₁
  obtain ⟨v₃, cv₃, qv₃, cv₄, qv₄, hv₃, hv₄, rfl, rfl⟩ := mem_support_compileFS_seq hv₂
  obtain ⟨hvfin, rfl, rfl⟩ := mem_support_compileFS_assign hv₄
  obtain ⟨ci, hInL, rfl⟩ := mem_support_compileFS_whileBound hv₃
  have hInS := compileLoop_support_potential (n := n)
    (body := genFSCosetInnerBody n)
    (cond := .mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM)))
    (P := fun v => v.regs regT = u.regs regT ∧ v.regs regX = u.regs regX ∧
      v.regs regXLim = u.regs regXLim ∧ v.regs regOldM = u.regs regOldM)
    (Φ := genPot) (B := fun v => v.regs regBudget) (unitC := 40 * B + 100)
    (fun v rv ⟨hTv, hXv, hXLv, hOMv⟩ hcv hrv => by
      obtain ⟨hTr, hXr, hXLr, _, hOMr, _, hBr, hPr, hcr⟩ :=
        genFSCosetInnerBody_support v rv hcv hrv
      exact ⟨⟨by rw [hTr, hTv], by rw [hXr, hXv], by rw [hXLr, hXLv],
        by rw [hOMr, hOMv]⟩, hBr, hPr, hcr⟩)
    n v₁
    ⟨by simp [hv1], by simp [hv1], by simp [hv1], by simp [hv1]⟩
    (v₃, ci, qv₃) (by simpa using hInL)
  obtain ⟨⟨hTi, hXi, hXLi, hOMi⟩, hBi, hPi, hci, hdropI⟩ := hInS
  dsimp only at hTi hXi hXLi hOMi hBi hPi hci hdropI
  have hInCond :
      (RAMExpr.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM))).eval v₁ ≠ 0 := by
    simp [hv1, hoku, hOMu]
  have hpot_v1 : genPot v₁ = genPot u := by simp [genPot, hv1]
  have hbud_v1 : v₁.regs regBudget = u.regs regBudget := by simp [hv1]
  have hdi : genPot v₃ + 1 ≤ genPot u := by
    rw [← hpot_v1]; exact hdropI (NeZero.pos n) hInCond
  have hpot_fin : genPot vfin = genPot v₃ := by simp [genPot, hvfin]
  have hbud_fin : vfin.regs regBudget = v₃.regs regBudget := by simp [hvfin]
  dsimp only
  refine ⟨by simp [hvfin, hTi], by simp [hvfin, hXi], by simp [hvfin, hXLi],
    by simp [hvfin, hOMi, hOMu], by omega, by omega, ?_⟩
  have h40 : 40 ≤ 40 * (genPot u - genPot v₃) := Nat.le_mul_of_pos_right 40 (by omega)
  have hmul : (40 * B + 100) * (genPot u - genPot v₃) + 40 ≤
      (40 * B + 140) * (genPot u - genPot v₃) := by
    have heq : (40 * B + 140) * (genPot u - genPot v₃) =
        (40 * B + 100) * (genPot u - genPot v₃) + 40 * (genPot u - genPot v₃) := by ring
    omega
  rw [hpot_v1] at hci; rw [hpot_fin]
  simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add, RAMExpr.cost_mul,
    RAMExpr.cost_lt] at hci ⊢
  omega

private theorem genFSStepProg_support {n : ℕ} [NeZero n] (s : RAMState) (res : RAMState × ℕ × ℕ)
    (hres : res ∈ ((genFSStepProg n).compileFS n s).support) :
    res.1.regs regX = s.regs regX ∧
    res.1.regs regXLim = s.regs regXLim ∧
    res.2.2 + res.1.regs regBudget ≤ s.regs regBudget ∧
    genPot res.1 ≤ genPot s ∧
    res.2.1 ≤ (80 * (Nat.log 2 n + 1) + 250) * (genPot s - genPot res.1) + 20 := by
  rcases res with ⟨sf, cf, qf⟩
  set B := Nat.log 2 n + 1
  unfold genFSStepProg at hres
  rcases mem_support_compileFS_ite hres with ⟨hEnter, cT, hrT, rfl⟩ | ⟨_, cT, hrT, rfl⟩
  · have hok0 : s.regs regOk ≠ 0 := by
      simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_mul,
        RAMExpr.eval_eq] at hEnter; intro h0; simp [h0] at hEnter
    rcases mem_support_compileFS_ite hrT with ⟨hTcond, cA, hrA, rfl⟩ | ⟨_, cA, hrA, rfl⟩
    · have hTlt : s.regs regT < B := by
        by_contra h; dsimp only [B] at h; simp [h] at hTcond
      simp only [ramSeq_cons_cons, ramSeq_singleton] at hrA
      obtain ⟨s₁, c₁, q₁, c₂, q₂, h₁, h₂, rfl, rfl⟩ := mem_support_compileFS_seq hrA
      obtain ⟨hs1, rfl, rfl⟩ := mem_support_compileFS_assign h₁
      obtain ⟨s₃, c₃, q₃, c₄, q₄, h₃, h₄, rfl, rfl⟩ := mem_support_compileFS_seq h₂
      obtain ⟨hs3, rfl, rfl⟩ := mem_support_compileFS_assign h₃
      obtain ⟨s₅, c₅, q₅, c₆, q₆, h₅, h₆, rfl, rfl⟩ := mem_support_compileFS_seq h₄
      obtain ⟨hs5, rfl, rfl⟩ := mem_support_compileFS_assign h₅
      obtain ⟨s₇, c₇, q₇, c₈, q₈, h₇, h₈, rfl, rfl⟩ := mem_support_compileFS_seq h₆
      obtain ⟨hs7, rfl, rfl⟩ := mem_support_compileFS_store h₇
      obtain ⟨sw, cw, qw, cp1, qp1, hw1, hp1, rfl, rfl⟩ := mem_support_compileFS_seq h₈
      obtain ⟨cw0, hord, rfl⟩ := mem_support_compileFS_whileBound hw1
      have hs7_regs : ∀ r, r ≠ regHit → r ≠ regK → r ≠ regCur → s₇.regs r = s.regs r := by
        intro r h1 h2 h3; simp [hs7, hs5, hs3, hs1, h1, h2, h3]
      have hord_c : (RAMExpr.mul (.reg regOk) (.eq (.reg regHit) (.const 0))).eval s₇ ≠ 0 := by
        simp [hs7, hs5, hs3, hs1, hok0]
      have hordS := compileLoop_support_potential (n := n)
        (cond := .mul (.reg regOk) (.eq (.reg regHit) (.const 0)))
        (P := fun u => u.regs regT = s.regs regT ∧ u.regs regX = s.regs regX ∧
          u.regs regXLim = s.regs regXLim)
        (Φ := genPot) (B := fun u => u.regs regBudget) (unitC := 40)
        (fun u r ⟨hTu, hXu, hXLu⟩ hc hr => by
          obtain ⟨hTr, hXr, hXLr, _, hBr, hPr, hcr⟩ := genFSOrderBody_support u r hc hr
          exact ⟨⟨by rw [hTr, hTu], by rw [hXr, hXu], by rw [hXLr, hXLu]⟩, hBr, hPr, hcr⟩)
        n s₇
        ⟨hs7_regs regT (by decide) (by decide) (by decide),
         hs7_regs regX (by decide) (by decide) (by decide),
         hs7_regs regXLim (by decide) (by decide) (by decide)⟩
        (sw, cw0, qw) (by simpa using hord)
      obtain ⟨⟨hTw, hXw, hXLw⟩, hBw, hPw, hcw, hdrop1⟩ := hordS
      dsimp only at hTw hXw hXLw hBw hPw hcw hdrop1
      have hd1 : genPot sw + 1 ≤ genPot s₇ := hdrop1 (NeZero.pos n) hord_c
      have hpotInit : genPot s₇ = genPot s := by
        simp [genPot, hs7_regs regBudget (by decide) (by decide) (by decide),
          hs7_regs regOk (by decide) (by decide) (by decide)]
      have hbudInit : s₇.regs regBudget = s.regs regBudget :=
        hs7_regs regBudget (by decide) (by decide) (by decide)
      rcases mem_support_compileFS_ite hp1 with ⟨hGood, cg, hrg, rfl⟩ | ⟨_, cg, hrg, rfl⟩
      · have hMpos : 0 < sw.regs regM := by
          simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_mul,
            RAMExpr.eval_lt] at hGood
          by_contra h0; push Not at h0
          have h0' : sw.regs regM = 0 := by omega
          simp [h0'] at hGood
        let cpLF := forUpProg regJ regJLim (.reg regT)
          (.store arrLFlat (.add (.mul (.reg regT) (.const B)) (.reg regJ))
            (.load arrCoord (.add (.mul (.reg regCur) (.const B)) (.reg regJ))))
        have hcpLF_pure : cpLF.IsPure := forUpProg_isPure trivial
        obtain ⟨u₁, cu₁, qu₁, cu₂, qu₂, hu₁, hu₂, rfl, rfl⟩ := mem_support_compileFS_seq hrg
        obtain ⟨hu1, rfl, rfl⟩ := mem_support_compileFS_store hu₁
        obtain ⟨u₃, cu₃, qu₃, cu₄, qu₄, hu₃, hu₄, rfl, rfl⟩ := mem_support_compileFS_seq hu₂
        obtain ⟨hu3, rfl, rfl⟩ := mem_support_compileFS_store hu₃
        obtain ⟨u₅, cu₅, qu₅, cu₆, qu₆, hu₅, hu₆, rfl, rfl⟩ := mem_support_compileFS_seq hu₄
        obtain ⟨hu5_s, hu5_c, rfl⟩ := mem_support_compileFS_pure hcpLF_pure hu₅
        obtain ⟨u₇, cu₇, qu₇, cu₈, qu₈, hu₇, hu₈, rfl, rfl⟩ := mem_support_compileFS_seq hu₆
        obtain ⟨hu7, rfl, rfl⟩ := mem_support_compileFS_assign hu₇
        obtain ⟨u₉, cu₉, qu₉, cu₁₀, qu₁₀, hu₉, hu₁₀, rfl, rfl⟩ := mem_support_compileFS_seq hu₈
        obtain ⟨hu9, rfl, rfl⟩ := mem_support_compileFS_assign hu₉
        obtain ⟨uR, cuR, quR, cuT, quT, huR, huT, rfl, rfl⟩ := mem_support_compileFS_seq hu₁₀
        obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_assign huT
        obtain ⟨cr, hOuterL, rfl⟩ := mem_support_compileFS_whileBound huR
        have hLFS := forUpProg_spec (by decide : regJ ≠ regJLim) (.reg regT)
          (.store arrLFlat (.add (.mul (.reg regT) (.const B)) (.reg regJ))
            (.load arrCoord (.add (.mul (.reg regCur) (.const B)) (.reg regJ)))) u₃
          (fun _ u => ∀ r, r ≠ regJ → r ≠ regJLim → u.regs r = u₃.regs r) 15
          (fun r h1 h2 => by simp [h1, h2])
          (fun _ u _ hJ hJL hreg =>
            ⟨by simp [hJ], by simp [hJL],
             fun r h1 h2 => by simp [h1, hreg r h1 h2],
             by simp⟩)
        have hreg_u5 : ∀ r, r ≠ regJ → r ≠ regJLim → u₅.regs r = sw.regs r := by
          intro r h1 h2; rw [hu5_s, hLFS.2.2.1 r h1 h2]; simp [hu3, hu1]
        have hcu5 : cu₅ ≤ 1 + 6 + s.regs regT * (15 + 7) := by
          rw [hu5_c]
          have h := hLFS.2.2.2
          have hst : RAMExpr.eval u₃ (.reg regT) = s.regs regT := by
            simp [hu3, hu1, hTw]
          simpa [cpLF, hst] using h
        have hR0_T : u₉.regs regT = s.regs regT := by
          simp [hu9, hu7, hreg_u5 regT (by decide) (by decide), hTw]
        have hR0_X : u₉.regs regX = s.regs regX := by
          simp [hu9, hu7, hreg_u5 regX (by decide) (by decide), hXw]
        have hR0_XL : u₉.regs regXLim = s.regs regXLim := by
          simp [hu9, hu7, hreg_u5 regXLim (by decide) (by decide), hXLw]
        have hR0_M : 0 < u₉.regs regOldM := by
          simp [hu9, hu7, hreg_u5 regM (by decide) (by decide), hMpos]
        have hR0_pot : genPot u₉ = genPot sw := by
          simp [genPot, hu9, hu7, hreg_u5 regBudget (by decide) (by decide),
            hreg_u5 regOk (by decide) (by decide)]
        have hR0_bud : u₉.regs regBudget = sw.regs regBudget := by
          simp [hu9, hu7, hreg_u5 regBudget (by decide) (by decide)]
        let outerCosetBody : RAMStmt := ramSeq
          [ .assign regHIdx (.const 0),
            .whileBound (.const n) (.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM)))
              (genFSCosetInnerBody n),
            .assign regPowIdx (.add (.reg regPowIdx) (.const 1)) ]
        have hOuterS := compileLoop_support_potential (n := n)
          (body := outerCosetBody)
          (cond := .mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK)))
          (P := fun u => u.regs regT = s.regs regT ∧ u.regs regX = s.regs regX ∧
            u.regs regXLim = s.regs regXLim ∧ 0 < u.regs regOldM)
          (Φ := genPot) (B := fun u => u.regs regBudget) (unitC := 40 * B + 140)
          (fun u r ⟨hTu, hXu, hXLu, hOMu⟩ hcu hr => by
            obtain ⟨hTr, hXr, hXLr, hOMr, hBr, hPr, hcr⟩ :=
              genFSCosetOuterBody_support u r hOMu hcu hr
            exact ⟨⟨by rw [hTr, hTu], by rw [hXr, hXu], by rw [hXLr, hXLu], hOMr⟩, hBr, hPr, hcr⟩)
          n u₉ ⟨hR0_T, hR0_X, hR0_XL, hR0_M⟩ (uR, cr, quR)
            (by simpa [outerCosetBody, ramSeq_cons_cons, ramSeq_singleton] using hOuterL)
        obtain ⟨⟨_, hXr, hXLr, _⟩, hBr, hPr, hcr, _⟩ := hOuterS
        dsimp only at hXr hXLr hBr hPr hcr
        have hpot_sf : genPot sf = genPot uR := by simp [genPot, hsf]
        have hbud_sf : sf.regs regBudget = uR.regs regBudget := by simp [hsf]
        dsimp only
        refine ⟨by simp [hsf, hXr], by simp [hsf, hXLr], by omega, by omega, ?_⟩
        have hTle : s.regs regT ≤ B := le_of_lt hTlt
        have hcr' : cr ≤ (40 * B + 140) * (genPot sw - genPot uR) + 6 := by
          rw [← hR0_pot]; simpa using hcr
        have hcw' : cw0 ≤ 40 * (genPot s - genPot sw) + 6 := by
          rw [← hpotInit]; simpa using hcw
        have hcu5' : cu₅ ≤ 7 + B * 22 := by
          have := Nat.mul_le_mul_right 22 hTle; omega
        have hcost_comb : ∀ d1 d2 c1 c2 c3 : ℕ, 1 ≤ d1 → c1 ≤ 40 * d1 + 6 → c2 ≤ 7 + B * 22 →
            c3 ≤ (40 * B + 140) * d2 + 6 →
            (c1 + c2 + c3) + 60 ≤ (80 * B + 250) * (d1 + d2) + 20 := by
          intro d1 d2 c1 c2 c3 hd1 hc1 hc2 hc3
          have h1 : 40 * d1 ≤ 40 * d1 := le_rfl
          have h2 : B * 22 + 59 ≤ (80 * B + 210) * d1 := by
            have := Nat.le_mul_of_pos_right (80 * B + 210) (by omega : 0 < d1); omega
          have h3 : (40 * B + 140) * d2 ≤ (80 * B + 250) * d2 :=
            Nat.mul_le_mul_right d2 (by omega)
          have hsplit : (80 * B + 250) * (d1 + d2) =
              40 * d1 + (80 * B + 210) * d1 + (80 * B + 250) * d2 := by ring
          omega
        have hcomb := hcost_comb (genPot s - genPot sw) (genPot sw - genPot uR)
          cw0 cu₅ cr (by omega) hcw' hcu5' hcr'
        have hsum_d : (genPot s - genPot sw) + (genPot sw - genPot uR) =
            genPot s - genPot uR := by omega
        rw [hsum_d] at hcomb
        rw [hpot_sf]; simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
                        RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt]; omega
      · obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_assign hrg
        have hpot_fin : genPot sf ≤ genPot sw := by
          rw [hsf]; exact genPot_le_of_setOk_zero sw
        have hbud_sf : sf.regs regBudget = sw.regs regBudget := by simp [hsf]
        dsimp only
        refine ⟨by simp [hsf, hXw], by simp [hsf, hXLw], by omega, by omega, ?_⟩
        have hcw' : cw0 ≤ 40 * (genPot s - genPot sw) + 6 := by
          rw [← hpotInit]; simpa using hcw
        have hd : 1 ≤ genPot s - genPot sf := by omega
        have hmono : 40 * (genPot s - genPot sw) ≤ 40 * (genPot s - genPot sf) :=
          Nat.mul_le_mul_left 40 (by omega)
        have hbig : 40 * (genPot s - genPot sf) + 45 ≤
            (80 * B + 250) * (genPot s - genPot sf) + 20 := by
          have h1 : 80 * B + 210 ≤ (80 * B + 210) * (genPot s - genPot sf) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hsp : (80 * B + 250) * (genPot s - genPot sf) =
              40 * (genPot s - genPot sf) + (80 * B + 210) * (genPot s - genPot sf) := by ring
          omega
        simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_mul,
          RAMExpr.cost_eq, RAMExpr.cost_lt]; omega
    · obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_assign hrA
      have hpot : genPot sf + 1 = genPot s := by simp [genPot, hsf, hok0]
      dsimp only
      refine ⟨by simp [hsf], by simp [hsf], by simp [hsf], by omega, ?_⟩
      simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_mul,
        RAMExpr.cost_eq, RAMExpr.cost_lt]; rw [show genPot s - genPot sf = 1 by omega]; omega
  · obtain ⟨hsf, rfl, rfl⟩ := mem_support_compileFS_skip hrT
    subst hsf; dsimp only
    exact ⟨rfl, rfl, by simp, le_rfl, by simp⟩

private theorem genFSMainProg_support {n : ℕ} [NeZero n] (s : RAMState) (res : RAMState × ℕ × ℕ)
    (hres : res ∈ ((genFSMainProg n).compileFS n s).support) :
    res.2.2 + res.1.regs regBudget ≤ s.regs regBudget ∧
    res.2.1 ≤ (80 * (Nat.log 2 n + 1) + 250) * genPot s + 35 * n + 20 := by
  rcases res with ⟨sf, cf, qf⟩
  set B := Nat.log 2 n + 1
  set U := 80 * B + 250
  have hloop : ∀ (k : ℕ) (u : RAMState) (r : RAMState × ℕ × ℕ),
      r ∈ (RAMStmt.compileLoop
        (fun st => (RAMStmt.seq (genFSStepProg n)
          (.assign regX (.add (.reg regX) (.const 1)))).compileFS n st)
        (.lt (.reg regX) (.reg regXLim)) k u).support →
      r.2.2 + r.1.regs regBudget ≤ u.regs regBudget ∧
      genPot r.1 ≤ genPot u ∧
      r.2.1 ≤ U * (genPot u - genPot r.1) + 35 * k + 5 := by
    intro k
    induction k with
    | zero =>
      intro u r hr
      have hEq : r = (u, 1, 0) := by
        simpa [RAMStmt.compileLoop_zero, OracleComp.support] using hr
      subst hEq; dsimp only; exact ⟨by simp, le_rfl, by omega⟩
    | succ k ih =>
      intro u r hr
      simp only [RAMStmt.compileLoop_succ] at hr
      split_ifs at hr
      · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨⟨s1, c1, q1⟩, hstep, ⟨s2, c2, q2⟩, hrest, rfl⟩
        obtain ⟨sa, ca, qa, cb, qb, ha, hb, rfl, rfl⟩ := mem_support_compileFS_seq hstep
        obtain ⟨hs1, rfl, rfl⟩ := mem_support_compileFS_assign hb
        obtain ⟨_, _, hBa, hPa, hca⟩ := genFSStepProg_support u (sa, ca, qa) ha
        dsimp only at hBa hPa hca
        obtain ⟨hB2, hP2, hc2⟩ := ih s1 (s2, c2, q2) hrest
        dsimp only at hB2 hP2 hc2
        have hpot_inc : genPot s1 = genPot sa := by simp [genPot, hs1]
        have hbud_inc : s1.regs regBudget = sa.regs regBudget := by simp [hs1]
        rw [hpot_inc] at hP2 hc2; rw [hbud_inc] at hB2
        change ca ≤ U * (genPot u - genPot sa) + 20 at hca
        dsimp only at *
        refine ⟨by omega, by omega, ?_⟩
        have hmul : U * (genPot u - genPot sa) + U * (genPot sa - genPot s2) =
            U * (genPot u - genPot s2) := by rw [← Nat.mul_add]; congr 1; omega
        simp only [RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add,
          RAMExpr.cost_lt] at *; omega
      · have hEq : r = (u, (RAMExpr.lt (.reg regX) (.reg regXLim)).cost + 1, 0) := by
          simpa [OracleComp.support] using hr
        subst hEq; dsimp only
        refine ⟨by simp, le_rfl, ?_⟩
        simp only [RAMExpr.cost_reg, RAMExpr.cost_lt]; omega
  unfold genFSMainProg at hres
  simp only [forUpProg_eq] at hres
  obtain ⟨s₁, c₁, q₁, c₂, q₂, h₁, h₂, rfl, rfl⟩ := mem_support_compileFS_seq hres
  obtain ⟨hs1, rfl, rfl⟩ := mem_support_compileFS_assign h₁
  obtain ⟨s₃, c₃, q₃, c₄, q₄, h₃, h₄, rfl, rfl⟩ := mem_support_compileFS_seq h₂
  obtain ⟨hs3, rfl, rfl⟩ := mem_support_compileFS_assign h₃
  obtain ⟨cr, hcl, rfl⟩ := mem_support_compileFS_whileBound h₄
  have hs3_lim : s₃.regs regXLim = n := by simp [hs3, hs1]
  obtain ⟨hB, hP, hc⟩ := hloop n s₃ (sf, cr, q₄) (by simpa [hs3_lim] using hcl)
  dsimp only at hB hP hc
  have hpot0 : genPot s₃ = genPot s := by simp [genPot, hs3, hs1]
  have hbud0 : s₃.regs regBudget = s.regs regBudget := by simp [hs3, hs1]
  rw [hpot0] at hP hc; rw [hbud0] at hB
  have hle : U * (genPot s - genPot sf) ≤ U * genPot s := Nat.mul_le_mul_left U (Nat.sub_le _ _)
  dsimp only; simp only [RAMExpr.cost_const, RAMExpr.cost_reg] at *; exact ⟨by omega, by omega⟩

private theorem genFSPackProg_cost (n : ℕ) (s : RAMState) :
    ((genFSPackProg n).execPure s).2 ≤ 40 * (Nat.log 2 n + 2) ^ 2 + 40 := by
  set B := Nat.log 2 n + 1
  unfold genFSPackProg
  simp only [RAMStmt.execPure_assign, RAMStmt.execPure_ite]
  split_ifs with hc
  · have hTle : s.regs regT ≤ B := by
      simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_mul, RAMExpr.eval_eq,
        RAMExpr.eval_lt] at hc
      by_contra hgt; push Not at hgt
      have h0 : ¬ s.regs regT < Nat.log 2 n + 1 + 1 := by omega
      simp [h0] at hc
    let innerBody : RAMStmt :=
      .ite (.lt (.reg regJ) (.reg regX))
        (.store arrL (.add (.mul (.reg regX) (.reg regT)) (.reg regJ))
          (.load arrLFlat (.add (.mul (.reg regX) (.const B)) (.reg regJ))))
        (.store arrL (.add (.mul (.reg regX) (.reg regT)) (.reg regJ)) (.const 0))
    let outerBody := forUpProg regJ regJLim (.reg regT) innerBody
    have hOut := forUpProg_spec (by decide : regX ≠ regXLim) (.reg regT) outerBody s
      (fun _ u => u.regs regT = s.regs regT) (30 * B + 10) (by simp)
      (fun i u _ hX hXL hTu => by
        have hIn := forUpProg_spec (by decide : regJ ≠ regJLim) (.reg regT) innerBody u
          (fun _ v => v.regs regX = i ∧ v.regs regXLim = s.regs regT ∧ v.regs regT = s.regs regT)
          22 ⟨by simp [hX], by simpa using hXL, by simp [hTu]⟩
          (fun _ v _ hJ hJL ⟨hXv, hXLv, hTv⟩ => by
            by_cases hlt : v.regs regJ < v.regs regX
            · refine ⟨by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                           RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load,
                           RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                         simp [hJ],
                by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                     RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                     RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                   simp [hJL],
                ⟨by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                      RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                      RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                    simp [hXv],
                 by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                      RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                      RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                    simp [hXLv],
                 by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                      RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                      RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                    simp [hTv]⟩,
                by simp [innerBody, hlt]⟩
            · refine ⟨by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                           RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load,
                           RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                         simp [hJ],
                by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                     RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                     RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                   simp [hJL],
                ⟨by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                      RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                      RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                    simp [hXv],
                 by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                      RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                      RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                    simp [hXLv],
                 by simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                      RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                      RAMExpr.eval_mul, RAMExpr.eval_lt, hlt, ↓reduceIte]
                    simp [hTv]⟩,
                by simp [innerBody, hlt]⟩)
        have hinv := hIn.2.2.1; have hcin := hIn.2.2.2
        have hut : RAMExpr.eval u (.reg regT) = s.regs regT := by simpa using hTu
        rw [hut] at hcin
        dsimp only [outerBody]
        refine ⟨hinv.1, by simpa using hinv.2.1, by simp [hinv.2.2], ?_⟩
        simp only [RAMExpr.cost_reg] at hcin
        have : s.regs regT * 29 ≤ 30 * B := by nlinarith
        omega)
    have hcout : (forUpProg regX regXLim (.reg regT) outerBody |>.execPure s).2 ≤
        1 + 6 + s.regs regT * (30 * B + 10 + 7) := by
      simpa using hOut.2.2.2
    have hmul : s.regs regT * (30 * B + 10 + 7) ≤ 40 * (B + 1) ^ 2 := by nlinarith
    have hcc : (RAMExpr.mul (.reg regOk)
        (.mul (.eq (.reg regM) (.const n)) (.lt (.reg regT) (.const (B + 1))))).cost = 9 := by
      simp
    change (RAMExpr.mul (.reg regOk)
        (.mul (.eq (.reg regM) (.const n)) (.lt (.reg regT) (.const (B + 1))))).cost +
        (forUpProg regX regXLim (.reg regT) outerBody |>.execPure s).2 ≤ 40 * (B + 1) ^ 2 + 40
    rw [hcc]; omega
  · simp

/-- **Universal query and step bounds for `generatorsFSProg n`**: across **every** execution path
in `(generatorsFSProg n |>.compileFS n s₀).support` (even on arbitrary non-group / non-functional
oracle answers), `generatorsFSProg n` makes at most `3 * n` queries and `O(n log n)` RAM steps. -/
theorem generatorsFSProg_support_bounds {n : ℕ} [NeZero n] (s₀ : RAMState) :
    ∀ res ∈ ((generatorsFSProg n).compileFS n s₀).support,
      res.2.2 ≤ 3 * n ∧
      res.2.1 ≤ 400 * n * (Nat.log 2 n + 3) + 600 := by
  set B := Nat.log 2 n + 1
  intro ⟨sf, cf, qf⟩ hres
  rw [generatorsFSProg_eq] at hres
  simp only [ramSeq_cons_cons, ramSeq_singleton] at hres
  obtain ⟨s₁, c₁, q₁, c₂, q₂, h₁, h₂, rfl, rfl⟩ := mem_support_compileFS_seq hres
  obtain ⟨s₃, c₃, q₃, c₄, q₄, h₃, h₄, rfl, rfl⟩ := mem_support_compileFS_seq h₂
  obtain ⟨hB1, hq1, hc1⟩ := genFSInitProg_support_bounds s₀ (s₁, c₁, q₁) h₁
  obtain ⟨hB2, hc2⟩ := genFSMainProg_support s₁ (s₃, c₃, q₃) h₃
  dsimp only at hB1 hq1 hc1 hB2 hc2
  obtain ⟨_, hc4, rfl⟩ := mem_support_compileFS_pure (genFSPackProg_isPure n) h₄
  have hc3 := genFSPackProg_cost n s₃
  rw [← hc4] at hc3
  have hpot1 : genPot s₁ ≤ 2 * n + 1 := by
    simp only [genPot, hB1]; split_ifs <;> omega
  have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hn1 : 1 ≤ n := NeZero.pos n
  have hBsq : (B + 1) ^ 2 ≤ 3 * n * (B + 2) + 4 := by
    have hBle : B + 1 ≤ n + 2 := by omega
    nlinarith
  have hc2' : c₃ ≤ (80 * B + 250) * (2 * n + 1) + 35 * n + 20 := by
    have hmul := Nat.mul_le_mul_left (80 * B + 250) hpot1
    change c₃ ≤ (80 * B + 250) * genPot s₁ + 35 * n + 20 at hc2
    omega
  dsimp only
  refine ⟨by omega, ?_⟩
  have hB1 : 1 ≤ B := by omega
  nlinarith

/-- Structural `ProbOracleComp.IsQueryBounded` certificate for `generatorsFSProg n` (`≤ 3 * n`). -/
theorem generatorsFSProg_isQueryBounded {n : ℕ} [NeZero n] (s₀ : RAMState) :
    ProbOracleComp.IsQueryBounded ((generatorsFSProg n).compileFS n s₀) (3 * n) :=
  RAMStmt.compileFS_isQueryBounded_of_support (generatorsFSProg n) s₀ fun res hres =>
    (generatorsFSProg_support_bounds s₀ res hres).1

end Papers.arxiv_2606_23162

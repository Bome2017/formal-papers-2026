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
public import Papers.arxiv_2606_23162.GeneratorsFSBounds
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified Handle-Oracle Semantics and Sublinear RAM Primitives

Provides:
1. A unified deterministic handle-oracle interface `DetHandleOracle G op` and execution semantics
   `RAMStmt.execDetH` that instantiate identically to `execDetFS` (FS-model) and
   `ProbOracleComp.runWith (psHandler op) (compilePS s)` (PS-model) for every `.oracleMul`-only
   program (`RAMStmt.IsDetFS`), avoiding duplicated FS/PS proofs for BSGS subroutines.
2. Certified pure-RAM and handle-oracle subroutines with explicit mechanical step/query bounds:
   * `isqrtProg`: binary-search integer square root (`O(log x)` RAM steps, `0` queries).
   * `binSearchProg`: binary search on a sorted array (`O(log L)` RAM steps, `0` queries).
   * `ramPowProg`: repeated-squaring group exponentiation (`O(log e)` queries & RAM steps).

## Main definitions

* `DetHandleOracle`, `RAMStmt.execDetHLoop`, `RAMStmt.execDetH`, `fsHandleOracle`,
  `psHandleOracle`.
* `isqrtProg`, `binSearchProg`, `ramPowProg`.

## Main results

* `RAMStmt.execDetH_fsHandleOracle`, `RAMStmt.runWith_compilePS_of_isDetFS`.
* `forUpProg_detH_spec`, `isqrtProg_spec`, `binSearchProg_spec`, `ramPowProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

/-! ### Unified Deterministic Handle-Oracle Semantics (Shared Across FS and PS Models) -/

/-- An abstract deterministic multiplication-handle oracle over a magma `(G, op)`: valid handles
decode injectively to elements of `G`, and querying `mulStep ω h₁ h₂` on valid handles produces
a handle for `op a b` while preserving all previously decoded handles. -/
structure DetHandleOracle (G : Type) (op : G → G → G) where
  /-- Internal oracle state (e.g. `Unit` for FS-model, `Nodup` seen-list for PS-model). -/
  Ω : Type
  /-- Multiplication oracle transition returning `(handle, newOracleState)`. -/
  mulStep : Ω → ℕ → ℕ → ℕ × Ω
  /-- Partial decoding of handles into elements of `G`. -/
  decode : Ω → ℕ → Option G
  /-- Distinct handles decode to distinct elements of `G`. -/
  decode_inj : ∀ ω h₁ h₂ x, decode ω h₁ = some x → decode ω h₂ = some x → h₁ = h₂
  /-- Querying `mulStep` on two valid handles yields a handle for their product and extends
  `decode` monotonically. -/
  mul_spec : ∀ ω h₁ h₂ a b, decode ω h₁ = some a → decode ω h₂ = some b →
    let res := mulStep ω h₁ h₂
    decode res.2 res.1 = some (op a b) ∧
    (∀ k x, decode ω k = some x → decode res.2 k = some x)

/-- Loop helper for deterministic handle-oracle RAM execution. -/
@[expose]
def RAMStmt.execDetHLoop {G : Type} {op : G → G → G} {O : DetHandleOracle G op}
    (step : RAMState → O.Ω → RAMState × O.Ω × ℕ × ℕ) (cond : RAMExpr) :
    ℕ → RAMState → O.Ω → RAMState × O.Ω × ℕ × ℕ
  | 0, s, ω => (s, ω, 1, 0)
  | k + 1, s, ω =>
    if cond.eval s ≠ 0 then
      let (s₁, ω₁, c₁, q₁) := step s ω
      let (s₂, ω₂, c₂, q₂) := execDetHLoop step cond k s₁ ω₁
      (s₂, ω₂, cond.cost + c₁ + c₂, q₁ + q₂)
    else
      (s, ω, cond.cost + 1, 0)

/-- Deterministic handle-oracle RAM semantics for `.oracleMul`-only programs (`RAMStmt.IsDetFS`),
returning `(finalState, finalOracleState, exactSteps, exactQueries)`. -/
@[expose]
def RAMStmt.execDetH {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s : RAMState) (ω : O.Ω) : RAMStmt → RAMState × O.Ω × ℕ × ℕ
  | .skip => (s, ω, 1, 0)
  | .assign r e => (s.setReg r (e.eval s), ω, 1 + e.cost, 0)
  | .store a idx val => (s.setArr a (idx.eval s) (val.eval s), ω, 1 + idx.cost + val.cost, 0)
  | .seq s₁ s₂ =>
    let (st₁, ω₁, c₁, q₁) := s₁.execDetH O s ω
    let (st₂, ω₂, c₂, q₂) := s₂.execDetH O st₁ ω₁
    (st₂, ω₂, c₁ + c₂, q₁ + q₂)
  | .ite cond s₁ s₂ =>
    if cond.eval s ≠ 0 then
      let (st, ω', c, q) := s₁.execDetH O s ω
      (st, ω', cond.cost + c, q)
    else
      let (st, ω', c, q) := s₂.execDetH O s ω
      (st, ω', cond.cost + c, q)
  | .whileBound maxIter cond body =>
    let k := maxIter.eval s
    let (st, ω', c, q) := execDetHLoop (fun st' ω' => body.execDetH O st' ω') cond k s ω
    (st, ω', maxIter.cost + c, q)
  | .rand _ e => (s, ω, 1 + e.cost, 0)
  | .oracleSample _ => (s, ω, 1, 0)
  | .oracleMul r e₁ e₂ =>
    let (h, ω') := O.mulStep ω (e₁.eval s) (e₂.eval s)
    (s.setReg r h, ω', 1 + e₁.cost + e₂.cost, 1)

/-- Zero-iteration reduction for `execDetHLoop`. -/
theorem execDetHLoop_zero {G : Type} {op : G → G → G} {O : DetHandleOracle G op}
    (step : RAMState → O.Ω → RAMState × O.Ω × ℕ × ℕ) (cond : RAMExpr)
    (s : RAMState) (ω : O.Ω) :
    RAMStmt.execDetHLoop step cond 0 s ω = (s, ω, 1, 0) := rfl

/-- Successor-iteration reduction for `execDetHLoop`. -/
theorem execDetHLoop_succ {G : Type} {op : G → G → G} {O : DetHandleOracle G op}
    (step : RAMState → O.Ω → RAMState × O.Ω × ℕ × ℕ) (cond : RAMExpr)
    (k : ℕ) (s : RAMState) (ω : O.Ω) :
    RAMStmt.execDetHLoop step cond (k + 1) s ω =
      if cond.eval s ≠ 0 then
        let (s₁, ω₁, c₁, q₁) := step s ω
        let (s₂, ω₂, c₂, q₂) := RAMStmt.execDetHLoop step cond k s₁ ω₁
        (s₂, ω₂, cond.cost + c₁ + c₂, q₁ + q₂)
      else (s, ω, cond.cost + 1, 0) := rfl

/-- Reduction lemma for `execDetH` on `.skip`. -/
@[simp] theorem execDetH_skip {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s : RAMState) (ω : O.Ω) : RAMStmt.skip.execDetH O s ω = (s, ω, 1, 0) := rfl

/-- Reduction lemma for `execDetH` on `.assign`. -/
@[simp] theorem execDetH_assign {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s : RAMState) (ω : O.Ω) (r : ℕ) (e : RAMExpr) :
    (RAMStmt.assign r e).execDetH O s ω = (s.setReg r (e.eval s), ω, 1 + e.cost, 0) := rfl

/-- Reduction lemma for `execDetH` on `.store`. -/
@[simp] theorem execDetH_store {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s : RAMState) (ω : O.Ω) (a : ℕ) (i v : RAMExpr) :
    (RAMStmt.store a i v).execDetH O s ω =
      (s.setArr a (i.eval s) (v.eval s), ω, 1 + i.cost + v.cost, 0) := rfl

/-- Reduction lemma for `execDetH` on `.seq`. -/
@[simp] theorem execDetH_seq {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s : RAMState) (ω : O.Ω) (p q : RAMStmt) :
    (RAMStmt.seq p q).execDetH O s ω =
      let (st₁, ω₁, c₁, q₁) := p.execDetH O s ω
      let (st₂, ω₂, c₂, q₂) := q.execDetH O st₁ ω₁
      (st₂, ω₂, c₁ + c₂, q₁ + q₂) := rfl

/-- Reduction lemma for `execDetH` on `.ite`. -/
@[simp] theorem execDetH_ite {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s : RAMState) (ω : O.Ω) (c : RAMExpr) (p q : RAMStmt) :
    (RAMStmt.ite c p q).execDetH O s ω =
      if c.eval s ≠ 0 then
        let (st, ω', cs, qs) := p.execDetH O s ω
        (st, ω', c.cost + cs, qs)
      else
        let (st, ω', cs, qs) := q.execDetH O s ω
        (st, ω', c.cost + cs, qs) := rfl

/-- Reduction lemma for `execDetH` on `.whileBound`. -/
@[simp] theorem execDetH_whileBound {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s : RAMState) (ω : O.Ω) (maxIter cond : RAMExpr) (body : RAMStmt) :
    (RAMStmt.whileBound maxIter cond body).execDetH O s ω =
      let k := maxIter.eval s
      let (st, ω', c, q) := RAMStmt.execDetHLoop (fun st' ω' => body.execDetH O st' ω') cond k s ω
      (st, ω', maxIter.cost + c, q) := rfl

/-- Reduction lemma for `execDetH` on `.oracleMul`. -/
@[simp] theorem execDetH_oracleMul {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s : RAMState) (ω : O.Ω) (r : ℕ) (e₁ e₂ : RAMExpr) :
    (RAMStmt.oracleMul r e₁ e₂).execDetH O s ω =
      let (h, ω') := O.mulStep ω (e₁.eval s) (e₂.eval s)
      (s.setReg r h, ω', 1 + e₁.cost + e₂.cost, 1) := rfl

private theorem execDetHLoop_pure {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {body : RAMStmt} (ω : O.Ω)
    (hbody : ∀ st, body.execDetH O st ω = ((body.execPure st).1, ω, (body.execPure st).2, 0))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) :
    RAMStmt.execDetHLoop (fun st ω' => body.execDetH O st ω') cond k s ω =
      ((RAMStmt.execPureLoop (fun st => body.execPure st) cond k s).1, ω,
       (RAMStmt.execPureLoop (fun st => body.execPure st) cond k s).2, 0) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [RAMStmt.execDetHLoop, RAMStmt.execPureLoop_succ]
    split_ifs
    · simp only [hbody s, ih, add_zero]
    · rfl

/-- Pure `RAMStmt` programs preserve oracle state and incur zero queries under `execDetH`. -/
theorem RAMStmt.execDetH_pure {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {p : RAMStmt} (hp : p.IsPure) (s : RAMState) (ω : O.Ω) :
    p.execDetH O s ω = ((p.execPure s).1, ω, (p.execPure s).2, 0) := by
  induction p generalizing s with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [execDetH, RAMStmt.execPure_seq, ih₁ hp.1 s, ih₂ hp.2, add_zero]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [execDetH, RAMStmt.execPure_ite]
    split_ifs
    · rw [ih₁ hp.1 s]
    · rw [ih₂ hp.2 s]
  | whileBound maxIter cond body ih =>
    simp only [execDetH, RAMStmt.execPure_whileBound]
    rw [execDetHLoop_pure O ω (fun st => ih hp st)]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ => exact False.elim hp

/-- FS-model handle oracle for `(Fin n, op)`: valid handles are `0..n-1` decoding to `Fin n`. -/
@[expose]
def fsHandleOracle {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) :
    DetHandleOracle (Fin n) op where
  Ω := Unit
  mulStep _ h₁ h₂ := ((op ⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩
    ⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩).val, ())
  decode _ h := if hh : h < n then some ⟨h, hh⟩ else none
  decode_inj _ h₁ h₂ x hx₁ hx₂ := by
    split_ifs at hx₁ hx₂ with h1 h2
    · have := Option.some.inj (hx₁.trans hx₂.symm); exact congrArg Fin.val this
  mul_spec _ h₁ h₂ a b ha hb := by
    split_ifs at ha hb with h1 h2
    have ha' : (⟨h₁, h1⟩ : Fin n) = a := Option.some.inj ha
    have hb' : (⟨h₂, h2⟩ : Fin n) = b := Option.some.inj hb
    have hm1 : (⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = a := by
      rw [← ha']; exact Fin.ext (Nat.mod_eq_of_lt h1)
    have hm2 : (⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = b := by
      rw [← hb']; exact Fin.ext (Nat.mod_eq_of_lt h2)
    refine ⟨?_, fun _ _ h => h⟩
    dsimp only; rw [hm1, hm2]
    simp [(op a b).isLt]

private theorem execDetHLoop_fsHandleOracle {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {body : RAMStmt}
    (hbody : ∀ st, let r := body.execDetH (fsHandleOracle op) st ()
      (r.1, r.2.2.1, r.2.2.2) = body.execDetFS op st)
    (cond : RAMExpr) (k : ℕ) (s : RAMState) :
    let r := RAMStmt.execDetHLoop (fun st ω => body.execDetH (fsHandleOracle op) st ω) cond k s ()
    (r.1, r.2.2.1, r.2.2.2) =
      RAMStmt.execDetFSLoop (fun st => body.execDetFS op st) cond k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    dsimp only
    simp only [RAMStmt.execDetHLoop, execDetFSLoop_succ]
    split_ifs
    · have hb := hbody s; dsimp only at hb
      rcases h1 : body.execDetH (fsHandleOracle op) s () with ⟨s₁, ⟨⟩, c₁, q₁⟩
      rw [h1] at hb; dsimp only at hb; rw [← hb]
      have hi := ih s₁; dsimp only at hi
      rcases h2 : RAMStmt.execDetHLoop (fun st ω => body.execDetH (fsHandleOracle op) st ω)
        cond k s₁ () with ⟨s₂, ⟨⟩, c₂, q₂⟩
      rw [h2] at hi; dsimp only at hi; rw [← hi]
    · rfl

/-- `execDetH (fsHandleOracle op)` agrees identically with `execDetFS op` on every `IsDetFS`
program. -/
theorem RAMStmt.execDetH_fsHandleOracle {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {p : RAMStmt} (hp : p.IsDetFS) (s : RAMState) :
    let r := p.execDetH (fsHandleOracle op) s ()
    (r.1, r.2.2.1, r.2.2.2) = p.execDetFS op s := by
  induction p generalizing s with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [execDetH, execDetFS_seq]
    have h1 := ih₁ hp.1 s; dsimp only at h1
    rcases hr1 : s₁.execDetH (fsHandleOracle op) s () with ⟨st₁, ⟨⟩, c₁, q₁⟩
    rw [hr1] at h1; dsimp only at h1; rw [← h1]
    have h2 := ih₂ hp.2 st₁; dsimp only at h2
    rcases hr2 : s₂.execDetH (fsHandleOracle op) st₁ () with ⟨st₂, ⟨⟩, c₂, q₂⟩
    rw [hr2] at h2; dsimp only at h2; rw [← h2]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [execDetH, execDetFS_ite]
    split_ifs
    · have h1 := ih₁ hp.1 s; dsimp only at h1
      rcases hr1 : s₁.execDetH (fsHandleOracle op) s () with ⟨st₁, ⟨⟩, c₁, q₁⟩
      rw [hr1] at h1; dsimp only at h1; rw [← h1]
    · have h2 := ih₂ hp.2 s; dsimp only at h2
      rcases hr2 : s₂.execDetH (fsHandleOracle op) s () with ⟨st₂, ⟨⟩, c₂, q₂⟩
      rw [hr2] at h2; dsimp only at h2; rw [← h2]
  | whileBound maxIter cond body ih =>
    simp only [execDetH, execDetFS_whileBound]
    have hl := execDetHLoop_fsHandleOracle op (fun st => ih hp st) cond (maxIter.eval s) s
    dsimp only at hl
    rcases hr : execDetHLoop (fun st ω => body.execDetH (fsHandleOracle op) st ω) cond
      (maxIter.eval s) s () with ⟨st₁, ⟨⟩, c₁, q₁⟩
    rw [hr] at hl; dsimp only at hl; rw [← hl]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ => rfl

/-- Interning preserves list duplicate-freeness (`Nodup`). -/
theorem internElem_nodup {G : Type*} [DecidableEq G] (g : G) {seen : List G}
    (hn : seen.Nodup) : (internElem g seen).2.Nodup := by
  rw [internElem_eq_ite]
  split_ifs with h
  · exact hn
  · have hnot : g ∉ seen := fun hmem => h (List.idxOf_lt_length_of_mem hmem)
    exact List.nodup_append.mpr ⟨hn, List.nodup_singleton g,
      fun a ha b hb => by rw [List.mem_singleton.mp hb]; intro heq; exact hnot (heq ▸ ha)⟩

private theorem internElem_getElem?_self {G : Type*} [DecidableEq G] (g : G) (seen : List G) :
    (internElem g seen).2[(internElem g seen).1]? = some g := by
  rw [internElem_eq_ite]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; exact congrArg some (List.getElem_idxOf h)
  · rw [List.getElem?_append_right le_rfl]; simp

private theorem internElem_getElem?_old {G : Type*} [DecidableEq G] (g : G) (seen : List G)
    {k : ℕ} {x : G} (hk : seen[k]? = some x) : (internElem g seen).2[k]? = some x := by
  rw [internElem_eq_ite]
  split_ifs with h
  · exact hk
  · have hlt : k < seen.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.mp hge)] at hk; exact nomatch hk
    rw [List.getElem?_append_left hlt]; exact hk

/-- PS-model handle oracle for `(G, op)`: state is a duplicate-free `seen : List G`, handles are
list indices, and `mulStep` interns `op seen[h₁] seen[h₂]`. -/
@[expose]
def psHandleOracle {G : Type} [DecidableEq G] (op : G → G → G) :
    DetHandleOracle G op where
  Ω := { seen : List G // seen.Nodup }
  mulStep ω h₁ h₂ :=
    match ω.1[h₁]?, ω.1[h₂]? with
    | some a, some b =>
      let r := internElem (op a b) ω.1
      (r.1, ⟨r.2, internElem_nodup (op a b) ω.2⟩)
    | _, _ => (0, ω)
  decode ω h := ω.1[h]?
  decode_inj ω h₁ h₂ x hx₁ hx₂ := by
    have hl₁ : h₁ < ω.1.length := by
      by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hx₁; exact nomatch hx₁
    have hl₂ : h₂ < ω.1.length := by
      by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hx₂; exact nomatch hx₂
    rw [List.getElem?_eq_getElem hl₁] at hx₁
    rw [List.getElem?_eq_getElem hl₂] at hx₂
    exact (List.Nodup.getElem_inj_iff ω.2).mp (Option.some.inj (hx₁.trans hx₂.symm))
  mul_spec ω h₁ h₂ a b ha hb := by
    dsimp only; rw [ha, hb]
    exact ⟨internElem_getElem?_self (op a b) ω.1,
      fun _ _ hk => internElem_getElem?_old (op a b) ω.1 hk⟩

/-- Decoding under `psHandleOracle` looks up the observed list `ω.1`. -/
@[simp] theorem psHandleOracle_decode {G : Type} [DecidableEq G] (op : G → G → G)
    (ω : (psHandleOracle op).Ω) (h : ℕ) : (psHandleOracle op).decode ω h = ω.1[h]? := rfl

/-- `mulStep` under `psHandleOracle` interns `op a b` when both handles are valid. -/
theorem psHandleOracle_mulStep {G : Type} [DecidableEq G] (op : G → G → G)
    (ω : (psHandleOracle op).Ω) (h₁ h₂ : ℕ) :
    (psHandleOracle op).mulStep ω h₁ h₂ =
      match ω.1[h₁]?, ω.1[h₂]? with
      | some a, some b =>
        let r := internElem (op a b) ω.1
        (r.1, ⟨r.2, internElem_nodup (op a b) ω.2⟩)
      | _, _ => (0, ω) := rfl

private theorem runWith_compileLoop_ps {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) {body : RAMStmt}
    (hbody : ∀ st (ω : (psHandleOracle op).Ω),
      ProbOracleComp.runWith (psHandler op) (body.compilePS st) ω.1 =
        let r := body.execDetH (psHandleOracle op) st ω
        PMF.pure ((r.1, r.2.2.1, r.2.2.2), r.2.1.1))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) (ω : (psHandleOracle op).Ω) :
    ProbOracleComp.runWith (psHandler op)
        (RAMStmt.compileLoop (fun st => body.compilePS st) cond k s) ω.1 =
      let r := RAMStmt.execDetHLoop (fun st ω' => body.execDetH (psHandleOracle op) st ω')
        cond k s ω
      PMF.pure ((r.1, r.2.2.1, r.2.2.2), r.2.1.1) := by
  induction k generalizing s ω with
  | zero => simp [RAMStmt.compileLoop_zero, RAMStmt.execDetHLoop]
  | succ k ih =>
    simp only [RAMStmt.compileLoop_succ, RAMStmt.execDetHLoop]
    split_ifs
    · rw [ProbOracleComp.runWith_bind, hbody s ω, PMF.pure_bind]
      rcases hr1 : body.execDetH (psHandleOracle op) s ω with ⟨s₁, ω₁, c₁, q₁⟩
      dsimp only
      rw [ProbOracleComp.runWith_bind, ih s₁ ω₁, PMF.pure_bind]
      rcases hr2 : RAMStmt.execDetHLoop (fun st ω' => body.execDetH (psHandleOracle op) st ω')
        cond k s₁ ω₁ with ⟨s₂, ω₂, c₂, q₂⟩
      simp [ProbOracleComp.runWith_pure]
    · simp [ProbOracleComp.runWith_pure]

/-- Executing any `.oracleMul`-only (`IsDetFS`) `RAMStmt` via `compilePS` against `psHandler op`
produces the exact point mass `execDetH (psHandleOracle op)`. -/
theorem RAMStmt.runWith_compilePS_of_isDetFS {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) {p : RAMStmt} (hp : p.IsDetFS) (s : RAMState)
    (ω : (psHandleOracle op).Ω) :
    ProbOracleComp.runWith (psHandler op) (p.compilePS s) ω.1 =
      let r := p.execDetH (psHandleOracle op) s ω
      PMF.pure ((r.1, r.2.2.1, r.2.2.2), r.2.1.1) := by
  induction p generalizing s ω with
  | skip => rw [compilePS_skip, ProbOracleComp.runWith_pure]; rfl
  | assign _ _ => rw [compilePS_assign, ProbOracleComp.runWith_pure]; rfl
  | store _ _ _ => rw [compilePS_store, ProbOracleComp.runWith_pure]; rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [compilePS_seq, ProbOracleComp.runWith_bind, ih₁ hp.1 s ω, PMF.pure_bind]
    dsimp only [execDetH]
    rcases hr1 : s₁.execDetH (psHandleOracle op) s ω with ⟨st₁, ω₁, c₁, q₁⟩
    dsimp only
    rw [ProbOracleComp.runWith_bind, ih₂ hp.2 st₁ ω₁, PMF.pure_bind]
    rcases hr2 : s₂.execDetH (psHandleOracle op) st₁ ω₁ with ⟨st₂, ω₂, c₂, q₂⟩
    simp [ProbOracleComp.runWith_pure]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    rw [compilePS_ite]; dsimp only [execDetH]
    split_ifs
    · rw [ProbOracleComp.runWith_bind, ih₁ hp.1 s ω, PMF.pure_bind]
      rcases hr1 : s₁.execDetH (psHandleOracle op) s ω with ⟨st₁, ω₁, c₁, q₁⟩
      simp [ProbOracleComp.runWith_pure]
    · rw [ProbOracleComp.runWith_bind, ih₂ hp.2 s ω, PMF.pure_bind]
      rcases hr2 : s₂.execDetH (psHandleOracle op) s ω with ⟨st₂, ω₂, c₂, q₂⟩
      simp [ProbOracleComp.runWith_pure]
  | whileBound maxIter cond body ih =>
    rw [compilePS_whileBound, ProbOracleComp.runWith_bind,
      runWith_compileLoop_ps op (fun st ω' => ih hp st ω'), PMF.pure_bind]
    dsimp only [execDetH]
    rcases hr : execDetHLoop (fun st ω' => body.execDetH (psHandleOracle op) st ω') cond
      (maxIter.eval s) s ω with ⟨st₁, ω₁, c₁, q₁⟩
    simp [ProbOracleComp.runWith_pure]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul r e₁ e₂ =>
    rw [compilePS_oracleMul, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      psHandler_mul]
    dsimp only [execDetH, psHandleOracle]
    cases h1 : ω.1[e₁.eval s]? with
    | none =>
      simp only [PMF.pure_bind, ProbOracleComp.runWith_pure, Option.getD_none]
    | some a =>
      cases h2 : ω.1[e₂.eval s]? with
      | none =>
        simp only [PMF.pure_bind, ProbOracleComp.runWith_pure, Option.getD_none]
      | some b =>
        simp only [PMF.pure_bind, ProbOracleComp.runWith_pure, Option.getD_some]

/-- `forUpProg` invariant + exact step/query bound under `execDetH`. -/
theorem forUpProg_detH_spec {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {regIdx regLim : ℕ} (hne : regIdx ≠ regLim) (limit : RAMExpr) (body : RAMStmt)
    (s₀ : RAMState) (ω₀ : O.Ω) (Inv : ℕ → RAMState → O.Ω → Prop) (C Q : ℕ)
    (hinit : Inv 0 ((s₀.setReg regLim (limit.eval s₀)).setReg regIdx 0) ω₀)
    (hstep : ∀ i s ω, i < limit.eval s₀ → s.regs regIdx = i → s.regs regLim = limit.eval s₀ →
      Inv i s ω →
      let r := body.execDetH O s ω
      r.1.regs regIdx = i ∧ r.1.regs regLim = limit.eval s₀ ∧
      Inv (i + 1) (r.1.setReg regIdx (i + 1)) r.2.1 ∧
      r.2.2.1 ≤ C ∧ r.2.2.2 ≤ Q) :
    let res := (forUpProg regIdx regLim limit body).execDetH O s₀ ω₀
    res.1.regs regIdx = limit.eval s₀ ∧ res.1.regs regLim = limit.eval s₀ ∧
    Inv (limit.eval s₀) res.1 res.2.1 ∧
    res.2.2.1 ≤ limit.cost + 6 + limit.eval s₀ * (C + 7) ∧
    res.2.2.2 ≤ limit.eval s₀ * Q := by
  set N := limit.eval s₀
  set s₁ := (s₀.setReg regLim N).setReg regIdx 0
  let stepBody : RAMStmt := .seq body (.assign regIdx (.add (.reg regIdx) (.const 1)))
  have hloop : ∀ (rem i : ℕ) (s : RAMState) (ω : O.Ω), i + rem = N →
      s.regs regIdx = i → s.regs regLim = N → Inv i s ω →
      let r := RAMStmt.execDetHLoop (fun st ω' => stepBody.execDetH O st ω')
        (.lt (.reg regIdx) (.reg regLim)) rem s ω
      r.1.regs regIdx = N ∧ r.1.regs regLim = N ∧ Inv N r.1 r.2.1 ∧
      r.2.2.1 ≤ 1 + rem * (C + 7) ∧ r.2.2.2 ≤ rem * Q := by
    intro rem
    induction rem with
    | zero =>
      intro i s ω hsum hi hl hinv
      have hiN : i = N := by omega
      subst hiN; exact ⟨hi, hl, hinv, by simp [RAMStmt.execDetHLoop],
        by simp [RAMStmt.execDetHLoop]⟩
    | succ rem ih =>
      intro i s ω hsum hi hl hinv
      have hlt : i < N := by omega
      have hcond : (RAMExpr.lt (.reg regIdx) (.reg regLim)).eval s ≠ 0 := by
        simp [hi, hl, hlt]
      have hst := hstep i s ω hlt hi hl hinv
      rcases hr : body.execDetH O s ω with ⟨sb, ωb, cb, qb⟩
      rw [hr] at hst; dsimp only at hst
      obtain ⟨hbI, hbL, hinv', hcb, hqb⟩ := hst
      have hstep_eq : stepBody.execDetH O s ω = (sb.setReg regIdx (i + 1), ωb, cb + 4, qb) := by
        simp only [stepBody, execDetH_seq, hr, execDetH_assign, RAMExpr.eval_const,
          RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_add, hbI, add_zero]
      have hrec := ih (i + 1) (sb.setReg regIdx (i + 1)) ωb (by omega)
        (RAMState.setReg_regs_same _ _ _)
        (by rw [RAMState.setReg_regs_ne _ hne.symm]; exact hbL) hinv'
      dsimp only at hrec ⊢
      simp only [RAMStmt.execDetHLoop]
      split_ifs
      rw [hstep_eq]
      rcases hr2 : RAMStmt.execDetHLoop (fun st ω' => stepBody.execDetH O st ω')
        (.lt (.reg regIdx) (.reg regLim)) rem (sb.setReg regIdx (i + 1)) ωb with ⟨sf, ωf, cf, qf⟩
      rw [hr2] at hrec; dsimp only at hrec ⊢
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
      · have hc3 : (RAMExpr.lt (.reg regIdx) (.reg regLim)).cost = 3 := rfl
        rw [hc3]
        have hmul : (rem + 1) * (C + 7) = rem * (C + 7) + (C + 7) := by ring
        omega
      · have hmul : (rem + 1) * Q = rem * Q + Q := by ring
        omega
  have hs1_I : s₁.regs regIdx = 0 := RAMState.setReg_regs_same _ _ _
  have hs1_L : s₁.regs regLim = N := by
    rw [RAMState.setReg_regs_ne _ hne.symm, RAMState.setReg_regs_same]
  have hfin := hloop N 0 s₁ ω₀ (Nat.zero_add N) hs1_I hs1_L hinit
  have heq : (forUpProg regIdx regLim limit body).execDetH O s₀ ω₀ =
      let r := RAMStmt.execDetHLoop (fun st ω' => stepBody.execDetH O st ω')
        (.lt (.reg regIdx) (.reg regLim)) N s₁ ω₀
      (r.1, r.2.1, (1 + limit.cost) + (2 + (1 + r.2.2.1)), r.2.2.2) := by
    simp only [forUpProg_eq, execDetH_seq, RAMStmt.execDetH, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add,
      zero_add]
    rw [show (s₀.setReg regLim (limit.eval s₀)).setReg regIdx 0 = s₁ from rfl, hs1_L]
    rfl
  rw [heq]
  rcases hr : RAMStmt.execDetHLoop (fun st ω' => stepBody.execDetH O st ω')
    (.lt (.reg regIdx) (.reg regLim)) N s₁ ω₀ with ⟨sf, ωf, cf, qf⟩
  rw [hr] at hfin; dsimp only at hfin ⊢
  exact ⟨hfin.1, hfin.2.1, hfin.2.2.1, by omega, hfin.2.2.2.2⟩

/-! ### Pure-RAM Integer Square Root (`isqrtProg`) -/

/-- Pure `RAMStmt` computing `Nat.sqrt (s.regs regIn)` into `regLo` via `s.regs regBits`
binary-search steps (`0` queries, `O(bits)` RAM steps). -/
def isqrtProg (regIn regBits regLo regHi regMid regI regILim : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regLo (.const 0),
      .assign regHi (.add (.reg regIn) (.const 1)),
      forUpProg regI regILim (.reg regBits)
        (.ite (.lt (.add (.reg regLo) (.const 1)) (.reg regHi))
          (ramSeq
            [ .assign regMid (.div (.add (.reg regLo) (.reg regHi)) (.const 2)),
              .ite (.lt (.mul (.reg regMid) (.reg regMid)) (.add (.reg regIn) (.const 1)))
                (.assign regLo (.reg regMid))
                (.assign regHi (.reg regMid)) ])
          .skip) ]

/-- `isqrtProg` is a pure `RAMStmt`. -/
theorem isqrtProg_isPure (regIn regBits regLo regHi regMid regI regILim : ℕ) :
    (isqrtProg regIn regBits regLo regHi regMid regI regILim).IsPure :=
  ⟨trivial, trivial, forUpProg_isPure ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩

/-- Exact correctness and `O(bits)` step bound of `isqrtProg`: whenever
`s₀.regs regIn < 2 ^ (s₀.regs regBits)`, `regLo` receives `Nat.sqrt (s₀.regs regIn)`, all arrays
are preserved, and all registers outside `{regLo, regHi, regMid, regI, regILim}` are preserved. -/
theorem isqrtProg_spec {regIn regBits regLo regHi regMid regI regILim : ℕ}
    (hdist : List.Nodup [regIn, regBits, regLo, regHi, regMid, regI, regILim])
    (s₀ : RAMState) (hbits : s₀.regs regIn < 2 ^ (s₀.regs regBits)) :
    let res := (isqrtProg regIn regBits regLo regHi regMid regI regILim).execPure s₀
    res.1.regs regLo = Nat.sqrt (s₀.regs regIn) ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regLo → r ≠ regHi → r ≠ regMid → r ≠ regI → r ≠ regILim →
      res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 35 * (s₀.regs regBits) + 20 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨_, hInLo, hInHi, hInMid, hInI, hInL⟩, ⟨hBLo, hBHi, hBMid, hBI, hBL⟩,
    ⟨hLoHi, hLoMid, hLoI, hLoL⟩, ⟨hHiMid, hHiI, hHiL⟩, ⟨hMidI, hMidL⟩, hIL, _⟩ := hdist
  set x := s₀.regs regIn
  set bits := s₀.regs regBits
  set s1 := (s₀.setReg regLo 0).setReg regHi (x + 1)
  have hs1_bits : s1.regs regBits = bits := by
    simp only [s1, RAMState.setReg_regs_ne _ hBHi, RAMState.setReg_regs_ne _ hBLo, bits]
  let body : RAMStmt :=
    .ite (.lt (.add (.reg regLo) (.const 1)) (.reg regHi))
      (ramSeq
        [ .assign regMid (.div (.add (.reg regLo) (.reg regHi)) (.const 2)),
          .ite (.lt (.mul (.reg regMid) (.reg regMid)) (.add (.reg regIn) (.const 1)))
            (.assign regLo (.reg regMid))
            (.assign regHi (.reg regMid)) ])
      .skip
  let Inv (step : ℕ) (u : RAMState) : Prop :=
    u.regs regLo < u.regs regHi ∧
    u.regs regLo * u.regs regLo ≤ x ∧
    x < u.regs regHi * u.regs regHi ∧
    2 ^ step * (u.regs regHi - u.regs regLo - 1) ≤ x ∧
    u.arrs = s₀.arrs ∧
    (∀ r, r ≠ regLo → r ≠ regHi → r ≠ regMid → r ≠ regI → r ≠ regILim → u.regs r = s₀.regs r)
  have hLoop := forUpProg_spec hIL (.reg regBits) body s1 Inv 26
    ⟨by simp [s1, hLoHi, hLoI, hLoL, hHiI, hHiL],
     by simp [s1, hLoHi, hLoI, hLoL],
     by simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_ne _ hHiL, s1,
          RAMState.setReg_regs_same]; nlinarith,
     by simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_ne _ hHiL,
          RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hLoL,
          s1, RAMState.setReg_regs_same, RAMState.setReg_regs_ne _ hLoHi]; omega,
     by simp [s1],
     fun r h1 h2 _ h4 h5 => by
       simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h5, s1,
         RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1]⟩
    (fun step u hstep hI hL ⟨hLt, hLoSq, hHiSq, hGap, hArr, hReg⟩ => by
      have huIn : u.regs regIn = x := hReg regIn hInLo hInHi hInMid hInI hInL
      set lo := u.regs regLo
      set hi := u.regs regHi
      by_cases hbig : lo + 1 < hi
      · set mid := (lo + hi) / 2
        have hmid_lo : lo < mid := by omega
        have hmid_hi : mid < hi := by omega
        have h2gap_lo : 2 * (hi - mid - 1) ≤ hi - lo - 1 := by omega
        have h2gap_hi : 2 * (mid - lo - 1) ≤ hi - lo - 1 := by omega
        by_cases hsq : mid * mid < x + 1
        · have hbe : (body.execPure u).1 = (u.setReg regMid mid).setReg regLo mid ∧
              (body.execPure u).2 ≤ 26 := by
            simp only [body, RAMStmt.execPure_skip, RAMStmt.execPure_assign,
              RAMStmt.execPure_seq, RAMStmt.execPure_ite, ramSeq_cons_cons, ramSeq_singleton,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
              RAMExpr.eval_div, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_div, RAMExpr.cost_lt, lo, hi,
              hbig, ↓reduceIte, ite_one_ne_zero, RAMState.setReg_regs_same,
              RAMState.setReg_regs_ne _ hInMid, huIn, hsq, mid]
            exact ⟨trivial, by omega⟩
          rw [hbe.1]
          refine ⟨by simp [hLoI.symm, hMidI.symm, hI], by simp [hLoL.symm, hMidL.symm, hL],
            ⟨by simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_same,
                RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_ne _ hLoHi.symm,
                RAMState.setReg_regs_ne _ hHiMid]; exact hmid_hi,
             by simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_same]; omega,
             by simp only [RAMState.setReg_regs_ne _ hHiI,
               RAMState.setReg_regs_ne _ hLoHi.symm,
                RAMState.setReg_regs_ne _ hHiMid]; exact hHiSq,
             by simp only [RAMState.setReg_regs_ne _ hHiI,
               RAMState.setReg_regs_ne _ hLoHi.symm,
                RAMState.setReg_regs_ne _ hHiMid, RAMState.setReg_regs_ne _ hLoI,
                RAMState.setReg_regs_same]
                calc 2 ^ (step + 1) * (hi - mid - 1)
                    = 2 ^ step * (2 * (hi - mid - 1)) := by ring
                  _ ≤ 2 ^ step * (hi - lo - 1) := Nat.mul_le_mul_left _ h2gap_lo
                  _ ≤ x := hGap,
             by simp [hArr],
             fun r h1 h2 h3 h4 h5 => by
               simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h1,
                 RAMState.setReg_regs_ne _ h3]; exact hReg r h1 h2 h3 h4 h5⟩,
            hbe.2⟩
        · have hbe : (body.execPure u).1 = (u.setReg regMid mid).setReg regHi mid ∧
              (body.execPure u).2 ≤ 26 := by
            simp only [body, RAMStmt.execPure_skip, RAMStmt.execPure_assign,
              RAMStmt.execPure_seq, RAMStmt.execPure_ite, ramSeq_cons_cons, ramSeq_singleton,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
              RAMExpr.eval_div, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_div, RAMExpr.cost_lt, lo, hi,
              hbig, ↓reduceIte, ite_one_ne_zero, RAMState.setReg_regs_same,
              RAMState.setReg_regs_ne _ hInMid, huIn, hsq, ite_zero_ne_zero, mid]
            exact ⟨trivial, by omega⟩
          rw [hbe.1]
          refine ⟨by simp [hHiI.symm, hMidI.symm, hI], by simp [hHiL.symm, hMidL.symm, hL],
            ⟨by simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hLoHi,
                RAMState.setReg_regs_ne _ hLoMid, RAMState.setReg_regs_ne _ hHiI,
                RAMState.setReg_regs_same]; exact hmid_lo,
             by simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hLoHi,
                RAMState.setReg_regs_ne _ hLoMid]; exact hLoSq,
             by simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_same]; omega,
             by simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_same,
                RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hLoHi,
                RAMState.setReg_regs_ne _ hLoMid]
                calc 2 ^ (step + 1) * (mid - lo - 1)
                    = 2 ^ step * (2 * (mid - lo - 1)) := by ring
                  _ ≤ 2 ^ step * (hi - lo - 1) := Nat.mul_le_mul_left _ h2gap_hi
                  _ ≤ x := hGap,
             by simp [hArr],
             fun r h1 h2 h3 h4 h5 => by
               simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h2,
                 RAMState.setReg_regs_ne _ h3]; exact hReg r h1 h2 h3 h4 h5⟩,
            hbe.2⟩
      · have hbe : (body.execPure u).1 = u ∧ (body.execPure u).2 ≤ 26 := by
          simp only [body, RAMStmt.execPure_skip, RAMStmt.execPure_ite, RAMExpr.eval_const,
            RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_lt, RAMExpr.cost_const,
            RAMExpr.cost_reg, RAMExpr.cost_add, RAMExpr.cost_lt, lo, hi, hbig, ↓reduceIte,
            ite_zero_ne_zero]
          exact ⟨trivial, by omega⟩
        rw [hbe.1]
        refine ⟨hI, hL,
          ⟨by simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hHiI]; exact hLt,
           by simp only [RAMState.setReg_regs_ne _ hLoI]; exact hLoSq,
           by simp only [RAMState.setReg_regs_ne _ hHiI]; exact hHiSq,
           by simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_ne _ hLoI]
              have h0 : hi - lo - 1 = 0 := by omega
              rw [h0, mul_zero]; exact Nat.zero_le x,
           by simp [hArr],
           fun r h1 h2 h3 h4 h5 => by
             rw [RAMState.setReg_regs_ne _ h4]; exact hReg r h1 h2 h3 h4 h5⟩,
          hbe.2⟩)
  have hfin := hLoop.2.2.1
  have hcost := hLoop.2.2.2
  simp only [RAMExpr.eval_reg, hs1_bits, RAMExpr.cost_reg] at hfin hcost
  simp only [isqrtProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
    RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
    RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add]
  rw [RAMState.setReg_regs_ne _ hInLo]
  set sf := ((forUpProg regI regILim (.reg regBits) body).execPure s1).1
  set cf := ((forUpProg regI regILim (.reg regBits) body).execPure s1).2
  change sf.regs regLo = Nat.sqrt x ∧ sf.arrs = s₀.arrs ∧
    (∀ r, r ≠ regLo → r ≠ regHi → r ≠ regMid → r ≠ regI → r ≠ regILim → sf.regs r = s₀.regs r) ∧
    2 + (4 + cf) ≤ 35 * bits + 20
  obtain ⟨hLt, hLoSq, hHiSq, hGap, hArr, hReg⟩ := hfin
  have hgap0 : sf.regs regHi - sf.regs regLo - 1 = 0 := by
    by_contra hne
    have h2 : 2 ^ bits ≤ 2 ^ bits * (sf.regs regHi - sf.regs regLo - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hhi_eq : sf.regs regHi = sf.regs regLo + 1 := by omega
  rw [hhi_eq] at hHiSq
  refine ⟨Nat.eq_sqrt.mpr ⟨hLoSq, hHiSq⟩, hArr, hReg, by omega⟩

/-! ### Pure-RAM Binary Search (`binSearchProg`) -/

/-- Pure `RAMStmt` binary-searching sorted `arrK[0..len-1]` for `target` in `bits` iterations,
storing the lower-bound index in `regLo` (`0` queries, `O(bits)` RAM steps). -/
def binSearchProg (arrK regLen regBits regTarget regLo regHi regMid regI regILim : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regLo (.const 0),
      .assign regHi (.reg regLen),
      forUpProg regI regILim (.reg regBits)
        (.ite (.lt (.reg regLo) (.reg regHi))
          (ramSeq
            [ .assign regMid (.div (.add (.reg regLo) (.reg regHi)) (.const 2)),
              .ite (.lt (.load arrK (.reg regMid)) (.reg regTarget))
                (.assign regLo (.add (.reg regMid) (.const 1)))
                (.assign regHi (.reg regMid)) ])
          .skip) ]

/-- `binSearchProg` is a pure `RAMStmt`. -/
theorem binSearchProg_isPure (arrK regLen regBits regTarget regLo regHi regMid regI regILim : ℕ) :
    (binSearchProg arrK regLen regBits regTarget regLo regHi regMid regI regILim).IsPure :=
  ⟨trivial, trivial, forUpProg_isPure ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩

/-- Correctness and `O(bits)` step bound of `binSearchProg`: on sorted `arrK[0..len-1]` with
`len < 2 ^ bits`, `regLo` holds the exact lower-bound index `lo ≤ len` such that
`∀ i < lo, arrK[i] < target` and `∀ i, lo ≤ i → i < len → target ≤ arrK[i]`. In particular,
`lo < len ∧ arrK[lo] = target ↔ ∃ i < len, arrK[i] = target`. -/
theorem binSearchProg_spec {arrK regLen regBits regTarget regLo regHi regMid regI regILim : ℕ}
    (hdist : List.Nodup [regLen, regBits, regTarget, regLo, regHi, regMid, regI, regILim])
    (s₀ : RAMState)
    (hsorted : ∀ i j, i ≤ j → j < s₀.regs regLen → s₀.arrs arrK i ≤ s₀.arrs arrK j)
    (hbits : s₀.regs regLen < 2 ^ (s₀.regs regBits)) :
    let res :=
      (binSearchProg arrK regLen regBits regTarget regLo regHi regMid regI regILim).execPure s₀
    let lo := res.1.regs regLo
    lo ≤ s₀.regs regLen ∧
    (∀ i < lo, s₀.arrs arrK i < s₀.regs regTarget) ∧
    (∀ i, lo ≤ i → i < s₀.regs regLen → s₀.regs regTarget ≤ s₀.arrs arrK i) ∧
    ((lo < s₀.regs regLen ∧ s₀.arrs arrK lo = s₀.regs regTarget) ↔
      ∃ i < s₀.regs regLen, s₀.arrs arrK i = s₀.regs regTarget) ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regLo → r ≠ regHi → r ≠ regMid → r ≠ regI → r ≠ regILim →
      res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 35 * (s₀.regs regBits) + 20 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨_, _, hLenLo, hLenHi, hLenMid, hLenI, hLenL⟩,
    ⟨_, hBLo, hBHi, hBMid, hBI, hBL⟩, ⟨hTLo, hTHi, hTMid, hTI, hTL⟩,
    ⟨hLoHi, hLoMid, hLoI, hLoL⟩, ⟨hHiMid, hHiI, hHiL⟩, ⟨hMidI, hMidL⟩, hIL, _⟩ := hdist
  set len := s₀.regs regLen
  set bits := s₀.regs regBits
  set tgt := s₀.regs regTarget
  set s1 := (s₀.setReg regLo 0).setReg regHi len
  have hs1_bits : s1.regs regBits = bits := by
    simp only [s1, RAMState.setReg_regs_ne _ hBHi, RAMState.setReg_regs_ne _ hBLo, bits]
  let body : RAMStmt :=
    .ite (.lt (.reg regLo) (.reg regHi))
      (ramSeq
        [ .assign regMid (.div (.add (.reg regLo) (.reg regHi)) (.const 2)),
          .ite (.lt (.load arrK (.reg regMid)) (.reg regTarget))
            (.assign regLo (.add (.reg regMid) (.const 1)))
            (.assign regHi (.reg regMid)) ])
      .skip
  let Inv (step : ℕ) (u : RAMState) : Prop :=
    u.regs regLo ≤ u.regs regHi ∧ u.regs regHi ≤ len ∧
    2 ^ step * (u.regs regHi - u.regs regLo) ≤ len ∧
    (∀ i < u.regs regLo, s₀.arrs arrK i < tgt) ∧
    (∀ i, u.regs regHi ≤ i → i < len → tgt ≤ s₀.arrs arrK i) ∧
    u.arrs = s₀.arrs ∧
    (∀ r, r ≠ regLo → r ≠ regHi → r ≠ regMid → r ≠ regI → r ≠ regILim → u.regs r = s₀.regs r)
  have hLoop := forUpProg_spec hIL (.reg regBits) body s1 Inv 26
    ⟨by simp [s1, hLoHi, hLoI, hLoL, hHiI, hHiL],
     by simp [s1, hHiI, hHiL],
     by simp [s1, hLoHi, hLoI, hLoL, hHiI, hHiL],
     fun _ h => by simp [s1, hLoHi, hLoI, hLoL] at h,
     fun _ h1 h2 => by simp [s1, hHiI, hHiL] at h1; omega,
     by simp [s1],
     fun r h1 h2 _ h4 h5 => by
       simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h5, s1,
         RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1]⟩
    (fun step u _ hI hL ⟨hLe, hHiLe, hGap, hLeft, hRight, hArr, hReg⟩ => by
      have huT : u.regs regTarget = tgt := hReg regTarget hTLo hTHi hTMid hTI hTL
      set lo := u.regs regLo
      set hi := u.regs regHi
      by_cases hlt : lo < hi
      · set mid := (lo + hi) / 2
        have hmid_lo : lo ≤ mid := by omega
        have hmid_hi : mid < hi := by omega
        have h2lo : 2 * (hi - (mid + 1)) ≤ hi - lo := by omega
        have h2hi : 2 * (mid - lo) ≤ hi - lo := by omega
        by_cases hkm : s₀.arrs arrK mid < tgt
        · have hbe : (body.execPure u).1 = (u.setReg regMid mid).setReg regLo (mid + 1) ∧
              (body.execPure u).2 ≤ 26 := by
            simp only [body, RAMStmt.execPure_skip, RAMStmt.execPure_assign,
              RAMStmt.execPure_seq, RAMStmt.execPure_ite, ramSeq_cons_cons, ramSeq_singleton,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
              RAMExpr.eval_div, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_div, RAMExpr.cost_lt, lo, hi,
              hlt, ↓reduceIte, ite_one_ne_zero, RAMState.setReg_regs_same, RAMState.setReg_arrs,
              hArr, RAMState.setReg_regs_ne _ hTMid, huT, hkm, mid]
            exact ⟨trivial, by omega⟩
          rw [hbe.1]
          refine ⟨by simp [hLoI.symm, hMidI.symm, hI], by simp [hLoL.symm, hMidL.symm, hL],
            ⟨by simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_same,
                RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_ne _ hLoHi.symm,
                RAMState.setReg_regs_ne _ hHiMid]; omega,
             by simp only [RAMState.setReg_regs_ne _ hHiI,
               RAMState.setReg_regs_ne _ hLoHi.symm,
                RAMState.setReg_regs_ne _ hHiMid]; exact hHiLe,
             by simp only [RAMState.setReg_regs_ne _ hHiI,
               RAMState.setReg_regs_ne _ hLoHi.symm,
                RAMState.setReg_regs_ne _ hHiMid, RAMState.setReg_regs_ne _ hLoI,
                RAMState.setReg_regs_same]
                calc 2 ^ (step + 1) * (hi - (mid + 1))
                    = 2 ^ step * (2 * (hi - (mid + 1))) := by ring
                  _ ≤ 2 ^ step * (hi - lo) := Nat.mul_le_mul_left _ h2lo
                  _ ≤ len := hGap,
             fun i hi' => by
               simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_same] at hi'
               exact lt_of_le_of_lt (hsorted i mid (by omega) (by omega)) hkm,
             fun i hi1 hi2 => by
               simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_ne _ hLoHi.symm,
                 RAMState.setReg_regs_ne _ hHiMid] at hi1
               exact hRight i hi1 hi2,
             by simp [hArr],
             fun r h1 h2 h3 h4 h5 => by
               simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h1,
                 RAMState.setReg_regs_ne _ h3]; exact hReg r h1 h2 h3 h4 h5⟩,
            hbe.2⟩
        · have hbe : (body.execPure u).1 = (u.setReg regMid mid).setReg regHi mid ∧
              (body.execPure u).2 ≤ 26 := by
            simp only [body, RAMStmt.execPure_skip, RAMStmt.execPure_assign,
              RAMStmt.execPure_seq, RAMStmt.execPure_ite, ramSeq_cons_cons, ramSeq_singleton,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
              RAMExpr.eval_div, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_div, RAMExpr.cost_lt, lo, hi,
              hlt, ↓reduceIte, ite_one_ne_zero, RAMState.setReg_regs_same, RAMState.setReg_arrs,
              hArr, RAMState.setReg_regs_ne _ hTMid, huT, hkm, ite_zero_ne_zero, mid]
            exact ⟨trivial, by omega⟩
          rw [hbe.1]
          refine ⟨by simp [hHiI.symm, hMidI.symm, hI], by simp [hHiL.symm, hMidL.symm, hL],
            ⟨by simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hLoHi,
                RAMState.setReg_regs_ne _ hLoMid, RAMState.setReg_regs_ne _ hHiI,
                RAMState.setReg_regs_same]; exact hmid_lo,
             by simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_same]; omega,
             by simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_same,
                RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hLoHi,
                RAMState.setReg_regs_ne _ hLoMid]
                calc 2 ^ (step + 1) * (mid - lo)
                    = 2 ^ step * (2 * (mid - lo)) := by ring
                  _ ≤ 2 ^ step * (hi - lo) := Nat.mul_le_mul_left _ h2hi
                  _ ≤ len := hGap,
             fun i hi' => by
               simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hLoHi,
                 RAMState.setReg_regs_ne _ hLoMid] at hi'
               exact hLeft i hi',
             fun i hi1 hi2 => by
               simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_same] at hi1
               exact le_trans (not_lt.mp hkm) (hsorted mid i hi1 hi2),
             by simp [hArr],
             fun r h1 h2 h3 h4 h5 => by
               simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h2,
                 RAMState.setReg_regs_ne _ h3]; exact hReg r h1 h2 h3 h4 h5⟩,
            hbe.2⟩
      · have hbe : (body.execPure u).1 = u ∧ (body.execPure u).2 ≤ 26 := by
          simp only [body, RAMStmt.execPure_skip, RAMStmt.execPure_ite, RAMExpr.eval_reg,
            RAMExpr.eval_lt, RAMExpr.cost_reg, RAMExpr.cost_lt, lo, hi, hlt, ↓reduceIte,
            ite_zero_ne_zero]
          exact ⟨trivial, by omega⟩
        rw [hbe.1]
        refine ⟨hI, hL,
          ⟨by simp only [RAMState.setReg_regs_ne _ hLoI, RAMState.setReg_regs_ne _ hHiI]; exact hLe,
           by simp only [RAMState.setReg_regs_ne _ hHiI]; exact hHiLe,
           by simp only [RAMState.setReg_regs_ne _ hHiI, RAMState.setReg_regs_ne _ hLoI]
              have h0 : hi - lo = 0 := by omega
              rw [h0, mul_zero]; exact Nat.zero_le len,
           fun i hi' => by simp only [RAMState.setReg_regs_ne _ hLoI] at hi'; exact hLeft i hi',
           fun i hi1 hi2 => by
             simp only [RAMState.setReg_regs_ne _ hHiI] at hi1; exact hRight i hi1 hi2,
           by simp [hArr],
           fun r h1 h2 h3 h4 h5 => by
             rw [RAMState.setReg_regs_ne _ h4]; exact hReg r h1 h2 h3 h4 h5⟩,
          hbe.2⟩)
  have hfin := hLoop.2.2.1
  have hcost := hLoop.2.2.2
  simp only [RAMExpr.eval_reg, hs1_bits, RAMExpr.cost_reg] at hfin hcost
  simp only [binSearchProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
    RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const,
    RAMExpr.cost_reg]
  rw [RAMState.setReg_regs_ne _ hLenLo]
  set sf := ((forUpProg regI regILim (.reg regBits) body).execPure s1).1
  set cf := ((forUpProg regI regILim (.reg regBits) body).execPure s1).2
  change sf.regs regLo ≤ len ∧
    (∀ i < sf.regs regLo, s₀.arrs arrK i < tgt) ∧
    (∀ i, sf.regs regLo ≤ i → i < len → tgt ≤ s₀.arrs arrK i) ∧
    ((sf.regs regLo < len ∧ s₀.arrs arrK (sf.regs regLo) = tgt) ↔
      ∃ i < len, s₀.arrs arrK i = tgt) ∧
    sf.arrs = s₀.arrs ∧
    (∀ r, r ≠ regLo → r ≠ regHi → r ≠ regMid → r ≠ regI → r ≠ regILim → sf.regs r = s₀.regs r) ∧
    2 + (2 + cf) ≤ 35 * bits + 20
  obtain ⟨hLe, hHiLe, hGap, hLeft, hRight, hArr, hReg⟩ := hfin
  have hgap0 : sf.regs regHi - sf.regs regLo = 0 := by
    by_contra hne
    have h2 : 2 ^ bits ≤ 2 ^ bits * (sf.regs regHi - sf.regs regLo) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hlohi : sf.regs regLo = sf.regs regHi := by omega
  refine ⟨by omega, hLeft, fun i hi1 hi2 => hRight i (by omega) hi2, ?_, hArr, hReg, by omega⟩
  constructor
  · rintro ⟨hlt, heq⟩; exact ⟨sf.regs regLo, hlt, heq⟩
  · rintro ⟨i, hi, heq⟩
    have hge : sf.regs regLo ≤ i := by
      by_contra hlt
      exact absurd (hLeft i (not_le.mp hlt)) (by omega)
    have hlt_lo : sf.regs regLo < len := lt_of_le_of_lt hge hi
    have hle1 : tgt ≤ s₀.arrs arrK (sf.regs regLo) := hRight _ (by omega) hlt_lo
    have hle2 : s₀.arrs arrK (sf.regs regLo) ≤ tgt := by
      rw [← heq]; exact hsorted _ i hge hi
    exact ⟨hlt_lo, le_antisymm hle2 hle1⟩

/-! ### Repeated-Squaring Handle Exponentiation (`ramPowProg`) -/

/-- `.oracleMul`-only `RAMStmt` computing handle `a ^ e` into `regRes` by repeated squaring,
given identity handle `regId`, base handle `regBase`, exponent `regExp`, and bit bound `regBits`
(`e < 2 ^ bits`), using `≤ 2 * bits` queries and `≤ 35 * bits + 20` RAM steps. -/
def ramPowProg (regId regBase regExp regBits regRes regCur regE regI regILim : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regRes (.reg regId),
      .assign regCur (.reg regBase),
      .assign regE (.reg regExp),
      forUpProg regI regILim (.reg regBits)
        (ramSeq
          [ .ite (.mod (.reg regE) (.const 2))
              (.oracleMul regRes (.reg regRes) (.reg regCur)) .skip,
            .assign regE (.div (.reg regE) (.const 2)),
            .ite (.lt (.const 0) (.reg regE))
              (.oracleMul regCur (.reg regCur) (.reg regCur)) .skip ]) ]

/-- `ramPowProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem ramPowProg_isDetFS (regId regBase regExp regBits regRes regCur regE regI regILim : ℕ) :
    (ramPowProg regId regBase regExp regBits regRes regCur regE regI regILim).IsDetFS :=
  ⟨trivial, trivial, trivial,
   forUpProg_isDetFS ⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩⟩

/-- Exact correctness and `O(bits)` step/query bound of `ramPowProg` under any `DetHandleOracle`
for a commutative group `G` (`op = Mul.mul`), starting from an arbitrary initial accumulator
handle `init : G` in `regId` (returning `init * a ^ e`). -/
theorem ramPowProg_spec_mul {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {regId regBase regExp regBits regRes regCur regE regI regILim : ℕ}
    (hdist : List.Nodup [regId, regBase, regExp, regBits, regRes, regCur, regE, regI, regILim])
    (s₀ : RAMState) (ω₀ : O.Ω) (init a : G)
    (hinit : O.decode ω₀ (s₀.regs regId) = some init)
    (hbase : O.decode ω₀ (s₀.regs regBase) = some a)
    (hbits : s₀.regs regExp < 2 ^ (s₀.regs regBits)) :
    let res := (ramPowProg regId regBase regExp regBits regRes regCur regE regI regILim).execDetH
      O s₀ ω₀
    O.decode res.2.1 (res.1.regs regRes) = some (init * a ^ (s₀.regs regExp)) ∧
    (∀ k x, O.decode ω₀ k = some x → O.decode res.2.1 k = some x) ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regRes → r ≠ regCur → r ≠ regE → r ≠ regI → r ≠ regILim →
      res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ 35 * (s₀.regs regBits) + 20 ∧ res.2.2.2 ≤ 2 * (s₀.regs regBits) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨_, _, _, hIdR, hIdC, hIdE, hIdI, hIdL⟩,
    ⟨_, _, hBR, hBC, hBE, hBI, hBL⟩, ⟨_, hER, hEC, hEE, hEI, hEL⟩,
    ⟨hBiR, hBiC, hBiE, hBiI, hBiL⟩, ⟨hRC, hRE, hRI, hRL⟩,
    ⟨hCE, hCI, hCL⟩, ⟨hEI', hEL'⟩, hIL, _⟩ := hdist
  set e₀ := s₀.regs regExp
  set bits := s₀.regs regBits
  set s1 := ((s₀.setReg regRes (s₀.regs regId)).setReg regCur (s₀.regs regBase)).setReg regE e₀
  have hs1_b : s1.regs regBits = bits := by
    simp only [s1, RAMState.setReg_regs_ne _ hBiE, RAMState.setReg_regs_ne _ hBiC,
      RAMState.setReg_regs_ne _ hBiR, bits]
  let body : RAMStmt := ramSeq
    [ .ite (.mod (.reg regE) (.const 2))
        (.oracleMul regRes (.reg regRes) (.reg regCur)) .skip,
      .assign regE (.div (.reg regE) (.const 2)),
      .ite (.lt (.const 0) (.reg regE))
        (.oracleMul regCur (.reg regCur) (.reg regCur)) .skip ]
  let Inv (k : ℕ) (u : RAMState) (ω : O.Ω) : Prop :=
    ∃ (rval cval : G),
      O.decode ω (u.regs regRes) = some rval ∧
      O.decode ω (u.regs regCur) = some cval ∧
      u.regs regE = e₀ / 2 ^ k ∧
      rval * cval ^ (u.regs regE) = init * a ^ e₀ ∧
      (∀ h x, O.decode ω₀ h = some x → O.decode ω h = some x) ∧
      u.arrs = s₀.arrs ∧
      (∀ r, r ≠ regRes → r ≠ regCur → r ≠ regE → r ≠ regI → r ≠ regILim → u.regs r = s₀.regs r)
  have hLoop := forUpProg_detH_spec O hIL (.reg regBits) body s1 ω₀ Inv 24 2
    ⟨init, a,
      by simp [s1, hRI, hRL, hRE, hRC, hinit],
      by simp [s1, hCI, hCL, hCE, hbase],
      by simp [s1, hEI', hEL'],
      by simp [s1, hEI', hEL'],
      fun _ _ h => h, by simp [s1],
      fun r h1 h2 h3 h4 h5 => by
        simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h5, s1,
          RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h2,
          RAMState.setReg_regs_ne _ h1]⟩
    (fun k u ω _ hI hL ⟨rval, cval, hrD, hcD, huE, hprod, hMono, hArr, hReg⟩ => by
      set e := u.regs regE
      have he_div : e / 2 = e₀ / 2 ^ (k + 1) := by
        rw [huE, Nat.div_div_eq_div_mul, pow_succ]
      -- Step 1: optional multiply `regRes ← regRes * regCur`
      let st1 : RAMStmt := .ite (.mod (.reg regE) (.const 2))
        (.oracleMul regRes (.reg regRes) (.reg regCur)) .skip
      have hS1 : ∃ rval1 : G,
          let r1 := st1.execDetH O u ω
          O.decode r1.2.1 (r1.1.regs regRes) = some rval1 ∧
          O.decode r1.2.1 (r1.1.regs regCur) = some cval ∧
          r1.1.regs regE = e ∧ r1.1.regs regI = k ∧ r1.1.regs regILim = bits ∧
          rval1 * (cval * cval) ^ (e / 2) = init * a ^ e₀ ∧
          (∀ h x, O.decode ω h = some x → O.decode r1.2.1 h = some x) ∧
          r1.1.arrs = s₀.arrs ∧
          (∀ r, r ≠ regRes → r ≠ regCur → r ≠ regE → r ≠ regI → r ≠ regILim →
            r1.1.regs r = s₀.regs r) ∧
          r1.2.2.1 ≤ 7 ∧ r1.2.2.2 ≤ 1 := by
        by_cases hodd : e % 2 ≠ 0
        · have hmod1 : e % 2 = 1 := by omega
          have hm := O.mul_spec ω (u.regs regRes) (u.regs regCur) rval cval hrD hcD
          have h1eq : st1.execDetH O u ω =
              (u.setReg regRes (O.mulStep ω (u.regs regRes) (u.regs regCur)).1,
               (O.mulStep ω (u.regs regRes) (u.regs regCur)).2, 6, 1) := by
            dsimp only [st1]
            rw [execDetH_ite]
            split_ifs with h
            · simp only [execDetH_oracleMul, RAMExpr.eval_reg, RAMExpr.cost_const,
                RAMExpr.cost_reg, RAMExpr.cost_mod]
            · exact absurd hodd h
          refine ⟨rval * cval, ?_⟩
          rw [h1eq]; dsimp only
          refine ⟨by rw [RAMState.setReg_regs_same]; exact hm.1,
            by rw [RAMState.setReg_regs_ne _ hRC.symm]; exact hm.2 _ _ hcD,
            by rw [RAMState.setReg_regs_ne _ hRE.symm],
            by rw [RAMState.setReg_regs_ne _ hRI.symm]; exact hI,
            by rw [RAMState.setReg_regs_ne _ hRL.symm]; simpa [hs1_b] using hL,
            ?_, hm.2, by simp [hArr],
            fun r h1 h2 h3 h4 h5 => by
              rw [RAMState.setReg_regs_ne _ h1]; exact hReg r h1 h2 h3 h4 h5,
            by omega, le_rfl⟩
          have he_eq : e = 2 * (e / 2) + 1 := by omega
          calc (rval * cval) * (cval * cval) ^ (e / 2)
              = rval * (cval * (cval ^ 2) ^ (e / 2)) := by rw [← sq, mul_assoc]
            _ = rval * cval ^ (2 * (e / 2) + 1) := by rw [← pow_mul, ← pow_succ']
            _ = rval * cval ^ e := by rw [← he_eq]
            _ = init * a ^ e₀ := hprod
        · have hev : e % 2 = 0 := by omega
          have h1eq : st1.execDetH O u ω = (u, ω, 4, 0) := by
            dsimp only [st1]
            rw [execDetH_ite]
            split_ifs with h
            · exact absurd h hodd
            · simp only [execDetH_skip, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mod]
          refine ⟨rval, ?_⟩
          rw [h1eq]; dsimp only
          refine ⟨hrD, hcD, rfl, hI, by simpa [hs1_b] using hL, ?_,
            fun _ _ h => h, hArr, hReg, by omega, Nat.zero_le 1⟩
          have he_eq : e = 2 * (e / 2) := by omega
          calc rval * (cval * cval) ^ (e / 2)
              = rval * (cval ^ 2) ^ (e / 2) := by rw [sq]
            _ = rval * cval ^ (2 * (e / 2)) := by rw [← pow_mul]
            _ = rval * cval ^ e := by rw [← he_eq]
            _ = init * a ^ e₀ := hprod
      rcases hS1 with ⟨rval1, h1R, h1C, h1E, h1I, h1L, h1P, h1M, h1A, h1Reg, h1c, h1q⟩
      rcases hr1 : st1.execDetH O u ω with ⟨u1, ω1, c1, q1⟩
      rw [hr1] at h1R h1C h1E h1I h1L h1M h1A h1Reg h1c h1q; dsimp only at *
      set u2 := u1.setReg regE (e / 2)
      -- Step 2: optional squaring `regCur ← regCur * regCur`
      let st3 : RAMStmt := .ite (.lt (.const 0) (.reg regE))
        (.oracleMul regCur (.reg regCur) (.reg regCur)) .skip
      have hbody_eq : body.execDetH O u ω =
          let (u3, ω3, c3, q3) := st3.execDetH O u2 ω1
          (u3, ω3, c1 + (4 + c3), q1 + q3) := by
        simp only [body, st1, st3, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hr1,
          execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_div,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_div, h1E, u2, zero_add]
      rw [hbody_eq]
      by_cases hpos : 0 < e / 2
      · have hm := O.mul_spec ω1 (u1.regs regCur) (u1.regs regCur) cval cval h1C h1C
        have h3eq : st3.execDetH O u2 ω1 =
            (u2.setReg regCur (O.mulStep ω1 (u1.regs regCur) (u1.regs regCur)).1,
             (O.mulStep ω1 (u1.regs regCur) (u1.regs regCur)).2, 6, 1) := by
          simp only [st3, execDetH_ite, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_lt,
            RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt, u2, RAMState.setReg_regs_same,
            hpos, ↓reduceIte, ite_one_ne_zero, execDetH_oracleMul, RAMState.setReg_regs_ne _ hCE]
        rw [h3eq]; dsimp only
        refine ⟨by simp [u2, hCI.symm, hEI'.symm, h1I],
          by simp [u2, hCL.symm, hEL'.symm, h1L, hs1_b],
          ⟨rval1, cval * cval,
            by simp only [RAMState.setReg_regs_ne _ hRI, RAMState.setReg_regs_ne _ hRC,
                u2, RAMState.setReg_regs_ne _ hRE]; exact hm.2 _ _ h1R,
            by simp only [RAMState.setReg_regs_ne _ hCI,
              RAMState.setReg_regs_same]; exact hm.1,
            by simp only [RAMState.setReg_regs_ne _ hEI', RAMState.setReg_regs_ne _ hCE.symm,
                u2, RAMState.setReg_regs_same, he_div],
            by simp only [RAMState.setReg_regs_ne _ hEI', RAMState.setReg_regs_ne _ hCE.symm,
                u2, RAMState.setReg_regs_same]; exact h1P,
            fun h x hx => hm.2 _ _ (h1M _ _ (hMono _ _ hx)),
            by simp [u2, h1A],
            fun r h1 h2 h3 h4 h5 => by
              simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h2, u2,
                RAMState.setReg_regs_ne _ h3]; exact h1Reg r h1 h2 h3 h4 h5⟩,
          by omega, by omega⟩
      · have he0 : e / 2 = 0 := by omega
        have h3eq : st3.execDetH O u2 ω1 = (u2, ω1, 4, 0) := by
          simp only [st3, execDetH_ite, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_lt,
            RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt, u2, RAMState.setReg_regs_same,
            hpos, ↓reduceIte, ite_zero_ne_zero, execDetH_skip]
        rw [h3eq]; dsimp only
        refine ⟨by simp [u2, hEI'.symm, h1I],
          by simp [u2, hEL'.symm, h1L, hs1_b],
          ⟨rval1, cval,
            by simp only [RAMState.setReg_regs_ne _ hRI, u2, RAMState.setReg_regs_ne _ hRE]
               exact h1R,
            by simp only [RAMState.setReg_regs_ne _ hCI, u2, RAMState.setReg_regs_ne _ hCE]
               exact h1C,
            by simp only [RAMState.setReg_regs_ne _ hEI', u2, RAMState.setReg_regs_same,
                he_div],
            by simp only [RAMState.setReg_regs_ne _ hEI', u2, RAMState.setReg_regs_same,
                he0, pow_zero, mul_one]; simpa [he0] using h1P,
            fun h x hx => h1M _ _ (hMono _ _ hx),
            by simp [u2, h1A],
            fun r h1 h2 h3 h4 h5 => by
              simp only [RAMState.setReg_regs_ne _ h4, u2, RAMState.setReg_regs_ne _ h3]
              exact h1Reg r h1 h2 h3 h4 h5⟩,
          by omega, by omega⟩)
  have hfin : Inv bits ((forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀).1
      ((forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀).2.1 := by
    simpa [hs1_b] using hLoop.2.2.1
  have hcost : ((forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀).2.2.1 ≤
      1 + 6 + bits * (24 + 7) := by
    simpa [hs1_b] using hLoop.2.2.2.1
  have hq : ((forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀).2.2.2 ≤ bits * 2 := by
    simpa [hs1_b] using hLoop.2.2.2.2
  have hres_eq : (ramPowProg regId regBase regExp regBits regRes regCur regE regI regILim).execDetH
      O s₀ ω₀ =
      let r := (forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀
      (r.1, r.2.1, 6 + r.2.2.1, r.2.2.2) := by
    simp only [ramPowProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_assign,
      RAMExpr.eval_reg, RAMExpr.cost_reg, RAMState.setReg_regs_ne _ hBR,
      RAMState.setReg_regs_ne _ hEC, RAMState.setReg_regs_ne _ hER, zero_add]
    change let r := (forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀
      (r.1, r.2.1, 2 + (2 + (2 + r.2.2.1)), r.2.2.2) = (r.1, r.2.1, 6 + r.2.2.1, r.2.2.2)
    dsimp only
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
  rw [hres_eq]; dsimp only
  rcases hfin with ⟨rval, cval, hrD, _, hE0, hprod, hMono, hArr, hReg⟩
  have hdiv0 : e₀ / 2 ^ bits = 0 := Nat.div_eq_of_lt hbits
  rw [hdiv0] at hE0
  rw [hE0, pow_zero, mul_one] at hprod
  rw [hprod] at hrD
  exact ⟨hrD, hMono, hArr, hReg, by omega, by omega⟩

/-- Exact correctness and `O(bits)` step/query bound of `ramPowProg` under any `DetHandleOracle`
for a commutative group `G` (`op = Mul.mul`). -/
theorem ramPowProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {regId regBase regExp regBits regRes regCur regE regI regILim : ℕ}
    (hdist : List.Nodup [regId, regBase, regExp, regBits, regRes, regCur, regE, regI, regILim])
    (s₀ : RAMState) (ω₀ : O.Ω) (a : G)
    (hid : O.decode ω₀ (s₀.regs regId) = some 1)
    (hbase : O.decode ω₀ (s₀.regs regBase) = some a)
    (hbits : s₀.regs regExp < 2 ^ (s₀.regs regBits)) :
    let res := (ramPowProg regId regBase regExp regBits regRes regCur regE regI regILim).execDetH
      O s₀ ω₀
    O.decode res.2.1 (res.1.regs regRes) = some (a ^ (s₀.regs regExp)) ∧
    (∀ k x, O.decode ω₀ k = some x → O.decode res.2.1 k = some x) ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regRes → r ≠ regCur → r ≠ regE → r ≠ regI → r ≠ regILim →
      res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ 35 * (s₀.regs regBits) + 20 ∧ res.2.2.2 ≤ 2 * (s₀.regs regBits) := by
  simpa [one_mul] using ramPowProg_spec_mul O hdist s₀ ω₀ 1 a hid hbase hbits

/-- Magma-independent universal query, step, and frame bounds for `ramPowProg` (valid under any
`DetHandleOracle`, even for non-groups). -/
theorem ramPowProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {regId regBase regExp regBits regRes regCur regE regI regILim : ℕ}
    (hdist : List.Nodup [regId, regBase, regExp, regBits, regRes, regCur, regE, regI, regILim])
    (s₀ : RAMState) (ω₀ : O.Ω) :
    let res := (ramPowProg regId regBase regExp regBits regRes regCur regE regI regILim).execDetH
      O s₀ ω₀
    res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regRes → r ≠ regCur → r ≠ regE → r ≠ regI → r ≠ regILim →
      res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ 35 * (s₀.regs regBits) + 20 ∧ res.2.2.2 ≤ 2 * (s₀.regs regBits) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩,
    ⟨_, _, hBR, _, _, _, _⟩, ⟨_, hER, hEC, _, _, _⟩,
    ⟨hBiR, hBiC, hBiE, _, _⟩, ⟨hRC, hRE, hRI, hRL⟩,
    ⟨hCE, hCI, hCL⟩, ⟨hEI', hEL'⟩, hIL, _⟩ := hdist
  set bits := s₀.regs regBits
  set s1 := ((s₀.setReg regRes (s₀.regs regId)).setReg regCur (s₀.regs regBase)).setReg regE
    (s₀.regs regExp)
  have hs1_b : s1.regs regBits = bits := by
    simp only [s1, RAMState.setReg_regs_ne _ hBiE, RAMState.setReg_regs_ne _ hBiC,
      RAMState.setReg_regs_ne _ hBiR, bits]
  let body : RAMStmt := ramSeq
    [ .ite (.mod (.reg regE) (.const 2))
        (.oracleMul regRes (.reg regRes) (.reg regCur)) .skip,
      .assign regE (.div (.reg regE) (.const 2)),
      .ite (.lt (.const 0) (.reg regE))
        (.oracleMul regCur (.reg regCur) (.reg regCur)) .skip ]
  let Inv (_ : ℕ) (u : RAMState) (_ : O.Ω) : Prop :=
    u.arrs = s₀.arrs ∧
    (∀ r, r ≠ regRes → r ≠ regCur → r ≠ regE → r ≠ regI → r ≠ regILim → u.regs r = s₀.regs r)
  have hLoop := forUpProg_detH_spec O hIL (.reg regBits) body s1 ω₀ Inv 24 2
    ⟨by simp [s1], fun r h1 h2 h3 h4 h5 => by
      simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h5, s1,
        RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h2,
        RAMState.setReg_regs_ne _ h1]⟩
    (fun _ u ω _ hI hL ⟨hArr, hReg⟩ => by
      let st1 : RAMStmt := .ite (.mod (.reg regE) (.const 2))
        (.oracleMul regRes (.reg regRes) (.reg regCur)) .skip
      have hS1 :
          let r1 := st1.execDetH O u ω
          r1.1.regs regI = u.regs regI ∧ r1.1.regs regILim = u.regs regILim ∧
          r1.1.arrs = s₀.arrs ∧
          (∀ r, r ≠ regRes → r ≠ regCur → r ≠ regE → r ≠ regI → r ≠ regILim →
            r1.1.regs r = s₀.regs r) ∧
          r1.2.2.1 ≤ 7 ∧ r1.2.2.2 ≤ 1 := by
        dsimp only [st1]
        rw [execDetH_ite]
        split_ifs
        · simp only [execDetH_oracleMul, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mod]
          exact ⟨RAMState.setReg_regs_ne u hRI.symm _, RAMState.setReg_regs_ne u hRL.symm _,
            by simp [hArr], fun r h1 h2 h3 h4 h5 => by
              rw [RAMState.setReg_regs_ne _ h1]; exact hReg r h1 h2 h3 h4 h5,
            by omega, le_rfl⟩
        · simp only [execDetH_skip, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mod]
          exact ⟨trivial, trivial, hArr, hReg, by omega, Nat.zero_le 1⟩
      rcases hr1 : st1.execDetH O u ω with ⟨u1, ω1, c1, q1⟩
      rw [hr1] at hS1; dsimp only at hS1
      obtain ⟨h1I, h1L, h1A, h1Reg, h1c, h1q⟩ := hS1
      set u2 := u1.setReg regE (u1.regs regE / 2)
      let st3 : RAMStmt := .ite (.lt (.const 0) (.reg regE))
        (.oracleMul regCur (.reg regCur) (.reg regCur)) .skip
      have hbody_eq : body.execDetH O u ω =
          let (u3, ω3, c3, q3) := st3.execDetH O u2 ω1
          (u3, ω3, c1 + (4 + c3), q1 + q3) := by
        simp only [body, st1, st3, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hr1,
          execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_div,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_div, u2, zero_add]
      rw [hbody_eq]
      dsimp only [st3]
      rw [execDetH_ite]
      split_ifs
      · simp only [execDetH_oracleMul, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
        refine ⟨by simp [u2, hCI.symm, hEI'.symm, h1I, hI],
          by simp [u2, hCL.symm, hEL'.symm, h1L, hL],
          ⟨by simp [u2, h1A], fun r h1 h2 h3 h4 h5 => by
            simp only [RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h2, u2,
              RAMState.setReg_regs_ne _ h3]
            exact h1Reg r h1 h2 h3 h4 h5⟩,
          by omega, by omega⟩
      · simp only [execDetH_skip, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
        refine ⟨by simp [u2, hEI'.symm, h1I, hI],
          by simp [u2, hEL'.symm, h1L, hL],
          ⟨by simp [u2, h1A], fun r h1 h2 h3 h4 h5 => by
            simp only [RAMState.setReg_regs_ne _ h4, u2, RAMState.setReg_regs_ne _ h3]
            exact h1Reg r h1 h2 h3 h4 h5⟩,
          by omega, by omega⟩)
  have hfin : Inv bits ((forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀).1
      ((forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀).2.1 := by
    simpa [hs1_b] using hLoop.2.2.1
  have hcost : ((forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀).2.2.1 ≤
      1 + 6 + bits * (24 + 7) := by
    simpa [hs1_b] using hLoop.2.2.2.1
  have hq : ((forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀).2.2.2 ≤ bits * 2 := by
    simpa [hs1_b] using hLoop.2.2.2.2
  have hres_eq : (ramPowProg regId regBase regExp regBits regRes regCur regE regI regILim).execDetH
      O s₀ ω₀ =
      let r := (forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀
      (r.1, r.2.1, 6 + r.2.2.1, r.2.2.2) := by
    simp only [ramPowProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_assign,
      RAMExpr.eval_reg, RAMExpr.cost_reg, RAMState.setReg_regs_ne _ hBR,
      RAMState.setReg_regs_ne _ hEC, RAMState.setReg_regs_ne _ hER, zero_add]
    let r := (forUpProg regI regILim (.reg regBits) body).execDetH O s1 ω₀
    change (r.1, r.2.1, 2 + (2 + (2 + r.2.2.1)), r.2.2.2) = (r.1, r.2.1, 6 + r.2.2.1, r.2.2.2)
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
  rw [hres_eq]; dsimp only
  exact ⟨hfin.1, hfin.2, by omega, by omega⟩

end Papers.arxiv_2606_23162

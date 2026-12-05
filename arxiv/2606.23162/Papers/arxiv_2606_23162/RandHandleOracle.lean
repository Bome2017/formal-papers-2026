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

public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.EventBind
public import Papers.arxiv_2606_23162.GeneratorsPSBounds
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Unified Stochastic Handle-Oracle Semantics (`RandHandleOracle`)

Provides the shared stochastic handle-oracle semantics (`RandHandleOracle`, `RAMStmt.runRandH`)
that instantiates identically to `compileFS` (`fsRandOracle`, `fsOnGroupRandOracle`) and
`compilePS` (`psRandOracle`) for `.rand`-free Oracle RAM programs, together with proper-subgroup
uniform sampling bounds, `IsFullGenPSInv`, transport helpers, and `forUpProg` probabilistic loop
invariants.

## Main definitions

* `RandHandleOracle`, `fsRandOracle`, `psRandOracle`, `fsOnGroupRandOracle`.
* `RAMStmt.IsRandFree`, `RAMStmt.runRandHLoop`, `RAMStmt.runRandH`, `IsFullGenPSInv`.

## Main results

* `RAMStmt.runRandH_of_isDetFS`, `RAMStmt.fsEval_compileFS_eq_runRandH`,
  `RAMStmt.runWith_compilePS_eq_runRandH`, `runRandH_fsOnGroup_eq`.
* `uniformOfFintype_subgroup_le_half`, `toOuterMeasure_le_of_support`,
  `runRandH_forUpProg_step`, `runRandH_forUpLoop_inv`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib
open scoped ENNReal

/-! ### Unified Stochastic Handle-Oracle Semantics (`RandHandleOracle`, `runRandH`) -/

/-- A handle oracle supporting both deterministic multiplication (`DetHandleOracle`) and uniform
element sampling (`sampleStep`). Instantiates identically to `compileFS` and `compilePS`. -/
structure RandHandleOracle (G : Type) [Fintype G] [Nonempty G] (op : G → G → G) extends
    DetHandleOracle G op where
  /-- Deterministic handle assignment upon sampling group element `x : G`. -/
  sampleStep : Ω → G → ℕ × Ω
  /-- External query charge per `.oracleSample` (`0` in FS-model, `1` in PS-model). -/
  sampleQ : ℕ
  /-- Sampling `x` returns a handle decoding to `x` and extends `decode` monotonically. -/
  sample_spec : ∀ ω x,
    let r := sampleStep ω x
    decode r.2 r.1 = some x ∧
    (∀ k y, decode ω k = some y → decode r.2 k = some y)

/-- FS-model stochastic handle oracle for `(Fin n, op)`. -/
abbrev fsRandOracle {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n) :
    RandHandleOracle (Fin n) op where
  Ω := Unit
  mulStep _ h₁ h₂ := ((op ⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩
    ⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩).val, ())
  decode _ h := if hh : h < n then some ⟨h, hh⟩ else none
  decode_inj _ h₁ h₂ x hx₁ hx₂ := by
    split_ifs at hx₁ hx₂ with h1 h2
    exact congrArg Fin.val (Option.some.inj (hx₁.trans hx₂.symm))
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
  sampleStep _ x := (x.val, ())
  sampleQ := 0
  sample_spec _ x := ⟨by simp [x.isLt], fun _ _ h => h⟩

/-- PS-model stochastic handle oracle for `(G, op)`. -/
abbrev psRandOracle {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] (op : G → G → G) :
    RandHandleOracle G op where
  toDetHandleOracle := psHandleOracle op
  sampleStep ω x :=
    let r := internElem x ω.1
    (r.1, ⟨r.2, internElem_nodup x ω.2⟩)
  sampleQ := 1
  sample_spec ω x := by
    refine ⟨?_, fun k y hk => ?_⟩
    · simp only [internElem_eq_ite]
      split_ifs with h
      · change ω.1[List.idxOf x ω.1]? = some x
        rw [List.getElem?_eq_getElem h]; exact congrArg some (List.getElem_idxOf h)
      · change (ω.1 ++ [x])[ω.1.length]? = some x
        rw [List.getElem?_append_right le_rfl]; simp
    · simp only [psHandleOracle_decode, internElem_eq_ite] at hk ⊢
      split_ifs with h
      · exact hk
      · have hlt : k < ω.1.length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hk; exact nomatch hk
        change (ω.1 ++ [x])[k]? = some y
        rw [List.getElem?_append_left hlt]; exact hk

/-- A `RAMStmt` is `.rand`-free if its only randomness comes from `.oracleSample`. -/
@[expose]
def RAMStmt.IsRandFree : RAMStmt → Prop
  | .skip => True
  | .assign _ _ => True
  | .store _ _ _ => True
  | .seq s₁ s₂ => s₁.IsRandFree ∧ s₂.IsRandFree
  | .ite _ s₁ s₂ => s₁.IsRandFree ∧ s₂.IsRandFree
  | .whileBound _ _ body => body.IsRandFree
  | .rand _ _ => False
  | .oracleSample _ => True
  | .oracleMul _ _ _ => True

/-- Every `IsDetFS` program is `.rand`-free. -/
theorem RAMStmt.IsDetFS.isRandFree {p : RAMStmt} (hp : p.IsDetFS) : p.IsRandFree := by
  induction p with
  | skip => trivial
  | assign _ _ => trivial
  | store _ _ _ => trivial
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | ite _ _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1, ih₂ hp.2⟩
  | whileBound _ _ _ ih => exact ih hp
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ => trivial

/-- Loop helper for stochastic handle-oracle RAM execution. -/
@[expose]
noncomputable def RAMStmt.runRandHLoop {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (step : RAMState → O.Ω → PMF (RAMState × O.Ω × ℕ × ℕ))
    (cond : RAMExpr) : ℕ → RAMState → O.Ω → PMF (RAMState × O.Ω × ℕ × ℕ)
  | 0, s, ω => PMF.pure (s, ω, 1, 0)
  | k + 1, s, ω =>
    if cond.eval s ≠ 0 then
      (step s ω).bind fun (s₁, ω₁, c₁, q₁) =>
        (runRandHLoop O step cond k s₁ ω₁).bind fun (s₂, ω₂, c₂, q₂) =>
          PMF.pure (s₂, ω₂, cond.cost + c₁ + c₂, q₁ + q₂)
    else
      PMF.pure (s, ω, cond.cost + 1, 0)

/-- Stochastic handle-oracle RAM semantics for `.rand`-free programs (`RAMStmt.IsRandFree`),
returning a `PMF` over `(finalState, finalOracleState, exactSteps, exactQueries)`. -/
@[expose]
noncomputable def RAMStmt.runRandH {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) :
    RAMStmt → PMF (RAMState × O.Ω × ℕ × ℕ)
  | .skip => PMF.pure (s, ω, 1, 0)
  | .assign r e => PMF.pure (s.setReg r (e.eval s), ω, 1 + e.cost, 0)
  | .store a i v => PMF.pure (s.setArr a (i.eval s) (v.eval s), ω, 1 + i.cost + v.cost, 0)
  | .seq s₁ s₂ =>
    (s₁.runRandH O s ω).bind fun (st₁, ω₁, c₁, q₁) =>
      (s₂.runRandH O st₁ ω₁).bind fun (st₂, ω₂, c₂, q₂) =>
        PMF.pure (st₂, ω₂, c₁ + c₂, q₁ + q₂)
  | .ite cond s₁ s₂ =>
    if cond.eval s ≠ 0 then
      (s₁.runRandH O s ω).bind fun (st, ω', c, q) => PMF.pure (st, ω', cond.cost + c, q)
    else
      (s₂.runRandH O s ω).bind fun (st, ω', c, q) => PMF.pure (st, ω', cond.cost + c, q)
  | .whileBound maxIter cond body =>
    (runRandHLoop O (fun st ω' => body.runRandH O st ω') cond (maxIter.eval s) s ω).bind
      fun (st, ω', c, q) => PMF.pure (st, ω', maxIter.cost + c, q)
  | .rand _ e => PMF.pure (s, ω, 1 + e.cost, 0)
  | .oracleSample r =>
    (Probability.PMF.uniformOfFintype G).map fun x =>
      let (h, ω') := O.sampleStep ω x
      (s.setReg r h, ω', 1, O.sampleQ)
  | .oracleMul r e₁ e₂ =>
    let (h, ω') := O.mulStep ω (e₁.eval s) (e₂.eval s)
    PMF.pure (s.setReg r h, ω', 1 + e₁.cost + e₂.cost, 1)

/-- Zero-iteration unfolding of `RAMStmt.runRandHLoop`. -/
theorem runRandHLoop_zero {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (step : RAMState → O.Ω → PMF (RAMState × O.Ω × ℕ × ℕ))
    (cond : RAMExpr) (s : RAMState) (ω : O.Ω) :
    RAMStmt.runRandHLoop O step cond 0 s ω = PMF.pure (s, ω, 1, 0) := rfl

/-- Successor-iteration unfolding of `RAMStmt.runRandHLoop`. -/
theorem runRandHLoop_succ {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (step : RAMState → O.Ω → PMF (RAMState × O.Ω × ℕ × ℕ))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) (ω : O.Ω) :
    RAMStmt.runRandHLoop O step cond (k + 1) s ω =
      if cond.eval s ≠ 0 then
        (step s ω).bind fun (s₁, ω₁, c₁, q₁) =>
          (RAMStmt.runRandHLoop O step cond k s₁ ω₁).bind fun (s₂, ω₂, c₂, q₂) =>
            PMF.pure (s₂, ω₂, cond.cost + c₁ + c₂, q₁ + q₂)
      else
        PMF.pure (s, ω, cond.cost + 1, 0) := rfl

/-- Reduction lemma for `runRandH` on `.skip`. -/
theorem runRandH_skip {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) :
    RAMStmt.skip.runRandH O s ω = PMF.pure (s, ω, 1, 0) := rfl

/-- Reduction lemma for `runRandH` on `.assign`. -/
theorem runRandH_assign {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) (r : ℕ) (e : RAMExpr) :
    (RAMStmt.assign r e).runRandH O s ω = PMF.pure (s.setReg r (e.eval s), ω, 1 + e.cost, 0) := rfl

/-- Reduction lemma for `runRandH` on `.store`. -/
theorem runRandH_store {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) (a : ℕ) (i v : RAMExpr) :
    (RAMStmt.store a i v).runRandH O s ω =
      PMF.pure (s.setArr a (i.eval s) (v.eval s), ω, 1 + i.cost + v.cost, 0) := rfl

/-- Reduction lemma for `runRandH` on `.seq`. -/
theorem runRandH_seq {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) (s₁ s₂ : RAMStmt) :
    (RAMStmt.seq s₁ s₂).runRandH O s ω =
      ((s₁.runRandH O s ω).bind fun (st₁, ω₁, c₁, q₁) =>
        (s₂.runRandH O st₁ ω₁).bind fun (st₂, ω₂, c₂, q₂) =>
          PMF.pure (st₂, ω₂, c₁ + c₂, q₁ + q₂)) := rfl

/-- Reduction lemma for `runRandH` on `.ite`. -/
theorem runRandH_ite {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) (cond : RAMExpr) (s₁ s₂ : RAMStmt) :
    (RAMStmt.ite cond s₁ s₂).runRandH O s ω =
      if cond.eval s ≠ 0 then
        (s₁.runRandH O s ω).bind fun (st, ω', c, q) => PMF.pure (st, ω', cond.cost + c, q)
      else
        (s₂.runRandH O s ω).bind fun (st, ω', c, q) => PMF.pure (st, ω', cond.cost + c, q) := rfl

/-- Reduction lemma for `runRandH` on `.whileBound`. -/
theorem runRandH_whileBound {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) (maxIter cond : RAMExpr)
    (body : RAMStmt) :
    (RAMStmt.whileBound maxIter cond body).runRandH O s ω =
      ((RAMStmt.runRandHLoop O (fun st ω' => body.runRandH O st ω') cond (maxIter.eval s) s ω).bind
        fun (st, ω', c, q) => PMF.pure (st, ω', maxIter.cost + c, q)) := rfl

/-- Reduction lemma for `runRandH` on `.oracleSample`. -/
theorem runRandH_oracleSample {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) (r : ℕ) :
    (RAMStmt.oracleSample r).runRandH O s ω =
      ((Probability.PMF.uniformOfFintype G).map fun x =>
        let (h, ω') := O.sampleStep ω x
        (s.setReg r h, ω', 1, O.sampleQ)) := rfl

/-- Reduction lemma for `runRandH` on `.oracleMul`. -/
theorem runRandH_oracleMul {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) (s : RAMState) (ω : O.Ω) (r : ℕ) (e₁ e₂ : RAMExpr) :
    (RAMStmt.oracleMul r e₁ e₂).runRandH O s ω =
      let (h, ω') := O.mulStep ω (e₁.eval s) (e₂.eval s)
      PMF.pure (s.setReg r h, ω', 1 + e₁.cost + e₂.cost, 1) := rfl

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map]

private theorem runRandHLoop_of_isDetFS {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) {body : RAMStmt}
    (hbody : ∀ st ω, body.runRandH O st ω = PMF.pure (body.execDetH O.toDetHandleOracle st ω))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) (ω : O.Ω) :
    RAMStmt.runRandHLoop O (fun st ω' => body.runRandH O st ω') cond k s ω =
      PMF.pure (RAMStmt.execDetHLoop (fun st ω' => body.execDetH O.toDetHandleOracle st ω')
        cond k s ω) := by
  induction k generalizing s ω with
  | zero => rfl
  | succ k ih =>
    simp only [runRandHLoop_succ, execDetHLoop_succ]
    split_ifs
    · rw [hbody s ω, PMF.pure_bind, ih, PMF.pure_bind]
    · rfl

/-- Deterministic `.oracleMul`-only programs (`IsDetFS`) execute deterministically under
`runRandH`, matching `execDetH` identically. -/
theorem RAMStmt.runRandH_of_isDetFS {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) {p : RAMStmt} (hp : p.IsDetFS) (s : RAMState) (ω : O.Ω) :
    p.runRandH O s ω = PMF.pure (p.execDetH O.toDetHandleOracle s ω) := by
  induction p generalizing s ω with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [runRandH_seq, execDetH_seq, ih₁ hp.1 s ω, PMF.pure_bind, ih₂ hp.2]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [runRandH_ite, execDetH_ite]
    split_ifs
    · rw [ih₁ hp.1 s ω, PMF.pure_bind]
    · rw [ih₂ hp.2 s ω, PMF.pure_bind]
  | whileBound maxIter cond body ih =>
    simp only [runRandH_whileBound, execDetH_whileBound]
    rw [runRandHLoop_of_isDetFS O (fun st ω' => ih hp st ω'), PMF.pure_bind]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ => rfl

private theorem fsEval_compileLoop_eq_runRandHLoop {n : ℕ} [NeZero n]
    (op : Fin n → Fin n → Fin n) {body : RAMStmt}
    (hbody : ∀ st, fsEval (body.compileFS n st) op =
      (body.runRandH (fsRandOracle op) st ()).map fun r => (r.1, r.2.2.1, r.2.2.2))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) :
    fsEval (RAMStmt.compileLoop (fun st => body.compileFS n st) cond k s) op =
      (RAMStmt.runRandHLoop (fsRandOracle op) (fun st ω => body.runRandH (fsRandOracle op) st ω)
        cond k s ()).map fun r => (r.1, r.2.2.1, r.2.2.2) := by
  induction k generalizing s with
  | zero =>
    rw [RAMStmt.compileLoop_zero, fsEval_pure, runRandHLoop_zero, pmf_map_pure]
  | succ k ih =>
    rw [RAMStmt.compileLoop_succ, runRandHLoop_succ]
    split_ifs
    · rw [fsEval_bind, hbody s, PMF.bind_map, PMF.map_bind]
      congr 1; funext ⟨s₁, ⟨⟩, c₁, q₁⟩
      dsimp only [Function.comp_apply]
      rw [fsEval_bind, ih s₁, PMF.bind_map, PMF.map_bind]
      congr 1; funext ⟨s₂, ⟨⟩, c₂, q₂⟩
      dsimp only [Function.comp_apply]
      rw [fsEval_pure, pmf_map_pure]
    · rw [fsEval_pure, pmf_map_pure]

/-- `fsEval (p.compileFS n s) op` agrees identically with `p.runRandH (fsRandOracle op) s ()`
(dropping the unit oracle state) for every `.rand`-free program `p`. -/
theorem RAMStmt.fsEval_compileFS_eq_runRandH {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {p : RAMStmt} (hp : p.IsRandFree) (s : RAMState) :
    fsEval (p.compileFS n s) op =
      (p.runRandH (fsRandOracle op) s ()).map fun r => (r.1, r.2.2.1, r.2.2.2) := by
  induction p generalizing s with
  | skip => rw [compileFS_skip, fsEval_pure, runRandH_skip, pmf_map_pure]
  | assign _ _ => rw [compileFS_assign, fsEval_pure, runRandH_assign, pmf_map_pure]
  | store _ _ _ => rw [compileFS_store, fsEval_pure, runRandH_store, pmf_map_pure]
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [compileFS_seq, fsEval_bind, ih₁ hp.1 s, PMF.bind_map, runRandH_seq, PMF.map_bind]
    congr 1; funext ⟨st₁, ⟨⟩, c₁, q₁⟩
    dsimp only [Function.comp_apply]
    rw [fsEval_bind, ih₂ hp.2 st₁, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨st₂, ⟨⟩, c₂, q₂⟩
    dsimp only [Function.comp_apply]
    rw [fsEval_pure, pmf_map_pure]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    rw [compileFS_ite, runRandH_ite]
    split_ifs
    · rw [fsEval_bind, ih₁ hp.1 s, PMF.bind_map, PMF.map_bind]
      congr 1; funext ⟨st, ⟨⟩, c, q⟩; dsimp only [Function.comp_apply]
      rw [fsEval_pure, pmf_map_pure]
    · rw [fsEval_bind, ih₂ hp.2 s, PMF.bind_map, PMF.map_bind]
      congr 1; funext ⟨st, ⟨⟩, c, q⟩; dsimp only [Function.comp_apply]
      rw [fsEval_pure, pmf_map_pure]
  | whileBound maxIter cond body ih =>
    rw [compileFS_whileBound, fsEval_bind,
      fsEval_compileLoop_eq_runRandHLoop op (fun st => ih hp st), PMF.bind_map, runRandH_whileBound,
      PMF.map_bind]
    congr 1; funext ⟨st, ⟨⟩, c, q⟩; dsimp only [Function.comp_apply]
    rw [fsEval_pure, pmf_map_pure]
  | rand _ _ => exact False.elim hp
  | oracleSample r =>
    rw [compileFS_oracleSample, fsEval_bind, fsEval_sample, runRandH_oracleSample, PMF.map_comp]
    have hn : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
    let eFin : Fin (n - 1 + 1) ≃ Fin n := finCongr hn
    have heq : (ProbComp.eval (ProbComp.unifFin (n - 1))).map eFin =
        Probability.PMF.uniformOfFintype (Fin n) := by
      rw [ProbComp.eval_unifFin]
      exact Probability.PMF.uniformOfFintype_map_equiv eFin
    rw [← heq, PMF.map_comp, PMF.map]
    congr 1; funext x
    rw [fsEval_pure]
    dsimp only [Function.comp_apply]
    have hlt : x.val < n := by omega
    have hval : (eFin x).val = x.val := rfl
    rw [hval, Nat.mod_eq_of_lt hlt]
  | oracleMul r e₁ e₂ =>
    rw [compileFS_oracleMul, fsEval_bind, fsEval_query, PMF.pure_bind, fsEval_pure,
      runRandH_oracleMul, pmf_map_pure]

private theorem runWith_compileLoop_ps_eq_runRandHLoop {G : Type} [Fintype G] [Nonempty G]
    [DecidableEq G] (op : G → G → G) {body : RAMStmt}
    (hbody : ∀ st (ω : (psRandOracle op).Ω),
      ProbOracleComp.runWith (psHandler op) (body.compilePS st) ω.1 =
        (body.runRandH (psRandOracle op) st ω).map fun r => ((r.1, r.2.2.1, r.2.2.2), r.2.1.1))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) (ω : (psRandOracle op).Ω) :
    ProbOracleComp.runWith (psHandler op)
        (RAMStmt.compileLoop (fun st => body.compilePS st) cond k s) ω.1 =
      (RAMStmt.runRandHLoop (psRandOracle op) (fun st ω' => body.runRandH (psRandOracle op) st ω')
        cond k s ω).map fun r => ((r.1, r.2.2.1, r.2.2.2), r.2.1.1) := by
  induction k generalizing s ω with
  | zero =>
    rw [RAMStmt.compileLoop_zero, ProbOracleComp.runWith_pure, runRandHLoop_zero, pmf_map_pure]
  | succ k ih =>
    rw [RAMStmt.compileLoop_succ, runRandHLoop_succ]
    split_ifs
    · rw [ProbOracleComp.runWith_bind, hbody s ω, PMF.bind_map, PMF.map_bind]
      congr 1; funext ⟨s₁, ω₁, c₁, q₁⟩
      dsimp only [Function.comp_apply]
      rw [ProbOracleComp.runWith_bind, ih s₁ ω₁, PMF.bind_map, PMF.map_bind]
      congr 1; funext ⟨s₂, ω₂, c₂, q₂⟩
      dsimp only [Function.comp_apply]
      rw [ProbOracleComp.runWith_pure, pmf_map_pure]
    · rw [ProbOracleComp.runWith_pure, pmf_map_pure]

/-- `ProbOracleComp.runWith (psHandler op) (p.compilePS s) ω.1` agrees identically with
`p.runRandH (psRandOracle op) s ω` (projecting the `Nodup` seen-list) for every `.rand`-free
program `p`. -/
theorem RAMStmt.runWith_compilePS_eq_runRandH {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]
    (op : G → G → G) {p : RAMStmt} (hp : p.IsRandFree) (s : RAMState)
    (ω : (psRandOracle op).Ω) :
    ProbOracleComp.runWith (psHandler op) (p.compilePS s) ω.1 =
      (p.runRandH (psRandOracle op) s ω).map fun r => ((r.1, r.2.2.1, r.2.2.2), r.2.1.1) := by
  induction p generalizing s ω with
  | skip => rw [compilePS_skip, ProbOracleComp.runWith_pure, runRandH_skip, pmf_map_pure]
  | assign _ _ => rw [compilePS_assign, ProbOracleComp.runWith_pure, runRandH_assign, pmf_map_pure]
  | store _ _ _ => rw [compilePS_store, ProbOracleComp.runWith_pure, runRandH_store, pmf_map_pure]
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [compilePS_seq, ProbOracleComp.runWith_bind, ih₁ hp.1 s ω, PMF.bind_map, runRandH_seq,
      PMF.map_bind]
    congr 1; funext ⟨st₁, ω₁, c₁, q₁⟩
    dsimp only [Function.comp_apply]
    rw [ProbOracleComp.runWith_bind, ih₂ hp.2 st₁ ω₁, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨st₂, ω₂, c₂, q₂⟩
    dsimp only [Function.comp_apply]
    rw [ProbOracleComp.runWith_pure, pmf_map_pure]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    rw [compilePS_ite, runRandH_ite]
    split_ifs
    · rw [ProbOracleComp.runWith_bind, ih₁ hp.1 s ω, PMF.bind_map, PMF.map_bind]
      congr 1; funext ⟨st, ω', c, q⟩; dsimp only [Function.comp_apply]
      rw [ProbOracleComp.runWith_pure, pmf_map_pure]
    · rw [ProbOracleComp.runWith_bind, ih₂ hp.2 s ω, PMF.bind_map, PMF.map_bind]
      congr 1; funext ⟨st, ω', c, q⟩; dsimp only [Function.comp_apply]
      rw [ProbOracleComp.runWith_pure, pmf_map_pure]
  | whileBound maxIter cond body ih =>
    rw [compilePS_whileBound, ProbOracleComp.runWith_bind,
      runWith_compileLoop_ps_eq_runRandHLoop op (fun st ω' => ih hp st ω'), PMF.bind_map,
      runRandH_whileBound, PMF.map_bind]
    congr 1; funext ⟨st, ω', c, q⟩; dsimp only [Function.comp_apply]
    rw [ProbOracleComp.runWith_pure, pmf_map_pure]
  | rand _ _ => exact False.elim hp
  | oracleSample r =>
    rw [compilePS_oracleSample, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      runRandH_oracleSample, PMF.map_comp, psHandler_sample, PMF.bind_map, PMF.map]
    congr 1
  | oracleMul r e₁ e₂ =>
    rw [compilePS_oracleMul, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      runRandH_oracleMul, pmf_map_pure, psHandler_mul]
    simp only [psHandleOracle_mulStep]
    cases h1 : ω.1[e₁.eval s]? <;> cases h2 : ω.1[e₂.eval s]? <;>
      simp [ProbOracleComp.runWith_pure]

private theorem genBSGSSampleBody_isRandFree : genBSGSSampleBody.IsRandFree :=
  ⟨⟨trivial, (memberHProg_isDetFS regCand).isRandFree, ⟨trivial, trivial⟩⟩, trivial⟩

private theorem genBSGSStageBody_isRandFree : genBSGSStageBody.IsRandFree :=
  ⟨⟨⟨buildSplitBoxProg_isDetFS.isRandFree, trivial,
    ⟨trivial, trivial, ⟨genBSGSSampleBody_isRandFree, trivial⟩⟩,
    ⟨trivial, bsgsOrderRelProg_isDetFS.isRandFree⟩⟩, trivial⟩, trivial⟩

/-- `genBSGSPhaseProg` is `.rand`-free (its only randomness comes from `.oracleSample`). -/
theorem genBSGSPhaseProg_isRandFree : genBSGSPhaseProg.IsRandFree :=
  ⟨trivial, trivial, trivial, trivial, (bsgsIdProg_isDetFS regCand).isRandFree,
    ⟨⟨trivial, trivial, ⟨genBSGSStageBody_isRandFree, trivial⟩⟩, trivial⟩,
    ⟨⟨packLFlatToLProg_isPure.isDetFS.isRandFree, trivial⟩, trivial⟩⟩

/-- `randomGeneratorsPSPhase` is `.rand`-free. -/
theorem randomGeneratorsPSPhase_isRandFree : randomGeneratorsPSPhase.IsRandFree :=
  ⟨genBSGSPhaseProg_isRandFree,
    ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩

/-- `randomGeneratorsFSProg n` is `.rand`-free. -/
theorem randomGeneratorsFSProg_isRandFree (n : ℕ) : (randomGeneratorsFSProg n).IsRandFree :=
  ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, genBSGSPhaseProg_isRandFree⟩

/-! ### Proper-Subgroup Uniform Sampling Bound -/

/-- A uniformly random element of a finite group `G` lands inside any proper subgroup `H ≠ ⊤` with
probability at most `1 / 2`. -/
theorem uniformOfFintype_subgroup_le_half {G : Type} [CommGroup G] [Fintype G] [Nonempty G]
    (H : Subgroup G) (hH : H ≠ ⊤) :
    (Probability.PMF.uniformOfFintype G).toOuterMeasure {x : G | x ∈ H} ≤ (2⁻¹ : ENNReal) := by
  classical
  have hcard : Fintype.card H * H.index = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_mul_index H
  have hposG : 0 < Fintype.card G := Fintype.card_pos
  have hidx2 : 2 ≤ H.index := by
    have hne1 : H.index ≠ 1 := fun h1 => hH (Subgroup.index_eq_one.mp h1)
    have hne0 : H.index ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcard; omega
    omega
  have h2H : 2 * Fintype.card H ≤ Fintype.card G := by nlinarith
  have hmeas : (Probability.PMF.uniformOfFintype G).toOuterMeasure {x : G | x ∈ H} =
      (Fintype.card H : ENNReal) * (Fintype.card G : ENNReal)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_fintype]
    have hsum : ∑ x : G, ({x : G | x ∈ H} : Set G).indicator
        (Probability.PMF.uniformOfFintype G) x =
        ∑ _x ∈ Finset.univ.filter (fun x : G => x ∈ H), (Fintype.card G : ENNReal)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ H
      · rw [Set.indicator_of_mem (show x ∈ {x : G | x ∈ H} from hx),
          Probability.PMF.uniformOfFintype_apply]
        simp only [hx, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show x ∉ {x : G | x ∈ H} from hx)]
        simp only [hx, ↓reduceIte]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact congrArg Nat.cast (Fintype.card_subtype (· ∈ H)).symm
  rw [hmeas]
  have hGne0 : (Fintype.card G : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hGtop : (Fintype.card G : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2ne0 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hle : (2 : ENNReal) * (Fintype.card H : ENNReal) ≤ (Fintype.card G : ENNReal) := by
    exact_mod_cast h2H
  calc (Fintype.card H : ENNReal) * (Fintype.card G : ENNReal)⁻¹
      = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * (Fintype.card H : ENNReal)) *
          (Fintype.card G : ENNReal)⁻¹ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2top, one_mul]
    _ ≤ (2 : ENNReal)⁻¹ * (Fintype.card G : ENNReal) * (Fintype.card G : ENNReal)⁻¹ := by
        gcongr
    _ = 2⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hGne0 hGtop, mul_one]

/-! ### Full-Group Generator Output Invariant (`IsFullGenPSInv`) and Transport Helpers -/

/-- Full-group generator basis invariant produced upon successful completion of `genBSGSPhaseProg`
(`regDone = 1`): `inv` generates all of `G`, `regN = |G|`, `t ≤ log₂ |G|`, `∏ K_i = |G|`,
`arrK`/`arrL` satisfy `RAMHasKL K L`, and `evalHom` is bijective (`Γ(K, L) ≃* G`). -/
@[expose]
def IsFullGenPSInv {G : Type} [CommGroup G] [Fintype G] (O : DetHandleOracle G (· * ·))
    (s : RAMState) (ω : O.Ω) : Prop :=
  ∃ inv : GenPSInv O s ω,
    inv.subgroup = ⊤ ∧
    s.regs regDone = 1 ∧
    s.regs regN = Fintype.card G ∧
    inv.t ≤ Nat.log 2 (Fintype.card G) ∧
    (∏ i : Fin inv.t, inv.K i) = Fintype.card G ∧
    RAMHasKL inv.K inv.L s ∧
    Function.Bijective
      (evalHom inv.K inv.L (fun i => by have := inv.hK2 i; omega) inv.a inv.hrel)

/-- Transport a `GenPSInv` across register/array-preserving state updates and monotone oracle
extensions. -/
@[expose]
def GenPSInv.transport {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s s' : RAMState} {ω ω' : O.Ω} (inv : GenPSInv O s ω)
    (hMono : ∀ h g, O.decode ω h = some g → O.decode ω' h = some g)
    (hId : s'.regs regId = s.regs regId) (hT : s'.regs regT = s.regs regT)
    (hH : s'.regs regHSize = s.regs regHSize) (hBi2 : s'.regs regBitsB2 = s.regs regBitsB2)
    (hGen : s'.arrs arrGen = s.arrs arrGen) (hK : s'.arrs arrK = s.arrs arrK)
    (hLF : s'.arrs arrLFlat = s.arrs arrLFlat) : GenPSInv O s' ω' where
  t := inv.t
  K := inv.K
  L := inv.L
  a := inv.a
  hK2 := inv.hK2
  hLlt := inv.hLlt
  hLzero := inv.hLzero
  hrel := inv.hrel
  hinj := inv.hinj
  hId := hId.symm ▸ hMono _ _ inv.hId
  hT := hT.trans inv.hT
  hHSize := hH.trans inv.hHSize
  hGen := fun i => (congrFun hGen i.val).symm ▸ hMono _ _ (inv.hGen i)
  hKarr := fun i => (congrFun hK i.val).trans (inv.hKarr i)
  hLFarr := fun i j hij => by
    rw [hBi2, congrFun hLF _]; exact inv.hLFarr i j hij

/-- `GenPSInv.transport` preserves `t`. -/
theorem GenPSInv.transport_t {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s s' : RAMState} {ω ω' : O.Ω} (inv : GenPSInv O s ω)
    (hMono : ∀ h g, O.decode ω h = some g → O.decode ω' h = some g)
    (hId : s'.regs regId = s.regs regId) (hT : s'.regs regT = s.regs regT)
    (hH : s'.regs regHSize = s.regs regHSize) (hBi2 : s'.regs regBitsB2 = s.regs regBitsB2)
    (hGen : s'.arrs arrGen = s.arrs arrGen) (hK : s'.arrs arrK = s.arrs arrK)
    (hLF : s'.arrs arrLFlat = s.arrs arrLFlat) :
    (inv.transport hMono hId hT hH hBi2 hGen hK hLF).t = inv.t := rfl

/-- `GenPSInv.transport` preserves `K`. -/
theorem GenPSInv.transport_K {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s s' : RAMState} {ω ω' : O.Ω} (inv : GenPSInv O s ω)
    (hMono : ∀ h g, O.decode ω h = some g → O.decode ω' h = some g)
    (hId : s'.regs regId = s.regs regId) (hT : s'.regs regT = s.regs regT)
    (hH : s'.regs regHSize = s.regs regHSize) (hBi2 : s'.regs regBitsB2 = s.regs regBitsB2)
    (hGen : s'.arrs arrGen = s.arrs arrGen) (hK : s'.arrs arrK = s.arrs arrK)
    (hLF : s'.arrs arrLFlat = s.arrs arrLFlat) :
    (inv.transport hMono hId hT hH hBi2 hGen hK hLF).K = inv.K := rfl

/-- `GenPSInv.transport` preserves `L`. -/
theorem GenPSInv.transport_L {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s s' : RAMState} {ω ω' : O.Ω} (inv : GenPSInv O s ω)
    (hMono : ∀ h g, O.decode ω h = some g → O.decode ω' h = some g)
    (hId : s'.regs regId = s.regs regId) (hT : s'.regs regT = s.regs regT)
    (hH : s'.regs regHSize = s.regs regHSize) (hBi2 : s'.regs regBitsB2 = s.regs regBitsB2)
    (hGen : s'.arrs arrGen = s.arrs arrGen) (hK : s'.arrs arrK = s.arrs arrK)
    (hLF : s'.arrs arrLFlat = s.arrs arrLFlat) :
    (inv.transport hMono hId hT hH hBi2 hGen hK hLF).L = inv.L := rfl

/-- Transport `SplitBoxReady` across array/register-preserving updates and monotone oracle
extensions. -/
theorem SplitBoxReady.transport {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s s' : RAMState} {ω ω' : O.Ω} {inv : GenPSInv O s ω}
    (hSB : SplitBoxReady O s ω inv)
    (hMono : ∀ h g, O.decode ω h = some g → O.decode ω' h = some g)
    (hArr : ∀ a, a ≠ arrPSCoord → s'.arrs a = s.arrs a)
    (hReg : ∀ r, (r = regT ∨ r = regId ∨ (80 ≤ r ∧ r ≤ 84) ∨ (100 ≤ r ∧ r ≤ 107)) →
      s'.regs r = s.regs r) :
    let inv' : GenPSInv O s' ω' := inv.transport hMono
      (hReg regId (Or.inr (Or.inl rfl))) (hReg regT (Or.inl rfl))
      (hReg regHSize (Or.inr (Or.inr (Or.inl (by decide)))))
      (hReg regBitsB2 (Or.inr (Or.inr (Or.inl (by decide)))))
      (hArr arrGen (by decide)) (hArr arrK (by decide)) (hArr arrLFlat (by decide))
    SplitBoxReady O s' ω' inv' := by
  dsimp only
  have hArith : SplitBoxArith s' :=
    { arith :=
        { hB1 := by rw [hReg regPSB (by right; right; left; decide)]; exact hSB.arith.arith.hB1
          hBbits := by
            rw [hReg regPSB (by right; right; left; decide),
              hReg regBitsB (by right; right; left; decide)]; exact hSB.arith.arith.hBbits
          hB2 := by
            rw [hReg regB2 (by right; right; left; decide),
              hReg regPSB (by right; right; left; decide)]; exact hSB.arith.arith.hB2
          hB2bits := by
            rw [hReg regB2 (by right; right; left; decide),
              hReg regBitsB2 (by right; right; left; decide)]; exact hSB.arith.arith.hB2bits
          hK2 := fun i hi => by
            rw [hReg regT (Or.inl rfl)] at hi; rw [hArr arrK (by decide)]
            exact hSB.arith.arith.hK2 i hi
          hHSize := by
            rw [hReg regHSize (by right; right; left; decide), hReg regT (Or.inl rfl),
              hArr arrK (by decide)]; exact hSB.arith.arith.hHSize
          hHle := by
            rw [hReg regHSize (by right; right; left; decide),
              hReg regB2 (by right; right; left; decide)]; exact hSB.arith.arith.hHle
          ht_lt := by
            rw [hReg regT (Or.inl rfl), hReg regBitsB2 (by right; right; left; decide)]
            exact hSB.arith.arith.ht_lt }
      hLenL_pos := by rw [hReg regLenL (by right; right; right; decide)]; exact hSB.arith.hLenL_pos
      hLenL_lt := by
        rw [hReg regLenL (by right; right; right; decide),
          hReg regPSB (by right; right; left; decide)]; exact hSB.arith.hLenL_lt
      hLenR_pos := by rw [hReg regLenR (by right; right; right; decide)]; exact hSB.arith.hLenR_pos
      hLenR_lt := by
        rw [hReg regLenR (by right; right; right; decide),
          hReg regPSB (by right; right; left; decide)]; exact hSB.arith.hLenR_lt
      hBitsL_le := by
        rw [hReg regBitsL (by right; right; right; decide),
          hReg regBitsB (by right; right; left; decide)]; exact hSB.arith.hBitsL_le
      hLenL_bits := by
        rw [hReg regLenL (by right; right; right; decide),
          hReg regBitsL (by right; right; right; decide)]; exact hSB.arith.hLenL_bits
      hZero := fun h => by
        rw [hReg regT (Or.inl rfl)] at h
        rw [hReg regLenL (by right; right; right; decide),
          hReg regLenR (by right; right; right; decide),
          hReg regBitsL (by right; right; right; decide)]; exact hSB.arith.hZero h
      hSplitIdx := fun h => by
        rw [hReg regT (Or.inl rfl)] at h
        rw [hReg regSplitIdx (by right; right; right; decide), hReg regT (Or.inl rfl)]
        exact hSB.arith.hSplitIdx h
      hPrefL := fun h => by
        rw [hReg regT (Or.inl rfl)] at h
        rw [hReg regPrefL (by right; right; right; decide),
          hReg regSplitIdx (by right; right; right; decide), hArr arrK (by decide)]
        exact hSB.arith.hPrefL h
      hSplitD := fun h => by
        rw [hReg regT (Or.inl rfl)] at h
        rw [hReg regSplitD (by right; right; right; decide),
          hReg regSplitIdx (by right; right; right; decide), hArr arrK (by decide)]
        exact hSB.arith.hSplitD h
      hSplitQ := fun h => by
        rw [hReg regT (Or.inl rfl)] at h
        rw [hReg regSplitQ (by right; right; right; decide),
          hReg regSplitD (by right; right; right; decide),
          hReg regSplitIdx (by right; right; right; decide), hArr arrK (by decide)]
        exact hSB.arith.hSplitQ h
      hLenL_eq := fun h => by
        rw [hReg regT (Or.inl rfl)] at h
        rw [hReg regLenL (by right; right; right; decide),
          hReg regPrefL (by right; right; right; decide),
          hReg regSplitD (by right; right; right; decide)]; exact hSB.arith.hLenL_eq h
      hLenR_eq := fun h => by
        rw [hReg regT (Or.inl rfl)] at h
        rw [hReg regLenR (by right; right; right; decide),
          hReg regSplitQ (by right; right; right; decide), hReg regT (Or.inl rfl),
          hReg regSplitIdx (by right; right; right; decide), hArr arrK (by decide)]
        exact hSB.arith.hLenR_eq h
      hSortedL := fun i j hij hj => by
        rw [hReg regLenL (by right; right; right; decide)] at hj
        rw [hArr arrSLK (by decide)]; exact hSB.arith.hSortedL i j hij hj }
  refine ⟨hArith, fun ht0 => ?_, fun ht i j hij hj => ?_, fun ht i hi => ?_,
    fun ht cL hcL => ?_, fun ht cR hcR => ?_⟩
  · rw [hArr arrSLK (by decide), hArr arrSRK (by decide)]
    obtain ⟨h1, h2⟩ := hSB.hZero ht0
    exact ⟨hMono _ _ h1, hMono _ _ h2⟩
  · rw [hReg regLenL (by right; right; right; decide)] at hj
    rw [hArr arrSLK (by decide)]; exact hSB.hSortedL ht i j hij hj
  · rw [hReg regLenL (by right; right; right; decide)] at hi ⊢
    rw [hArr arrSLK (by decide), hArr arrSLV (by decide),
      hReg regSplitIdx (by right; right; right; decide),
      hReg regSplitD (by right; right; right; decide)]
    obtain ⟨h1, h2⟩ := hSB.hTabL ht i hi
    exact ⟨h1, hMono _ _ h2⟩
  · rw [hReg regLenL (by right; right; right; decide)] at hcL ⊢
    rw [hArr arrSLK (by decide), hArr arrSLV (by decide),
      hReg regSplitIdx (by right; right; right; decide),
      hReg regSplitD (by right; right; right; decide)]
    obtain ⟨i, hi, hvi, hki⟩ := hSB.hHasL ht cL hcL
    exact ⟨i, hi, hvi, hMono _ _ hki⟩
  · rw [hReg regLenR (by right; right; right; decide)] at hcR
    rw [hArr arrSRK (by decide), hArr arrSRV (by decide),
      hReg regSplitIdx (by right; right; right; decide),
      hReg regSplitQ (by right; right; right; decide),
      hReg regSplitD (by right; right; right; decide)]
    obtain ⟨h1, h2⟩ := hSB.hTabR ht cR hcR
    exact ⟨hMono _ _ h1, h2⟩

/-- Transporting `GenPSInv` preserves its generated subgroup. -/
theorem GenPSInv.subgroup_transport {G : Type} [CommGroup G]
    {O : DetHandleOracle G (· * ·)} {s s' : RAMState} {ω ω' : O.Ω} (inv : GenPSInv O s ω)
    (hMono : ∀ h g, O.decode ω h = some g → O.decode ω' h = some g)
    (hId : s'.regs regId = s.regs regId) (hT : s'.regs regT = s.regs regT)
    (hH : s'.regs regHSize = s.regs regHSize) (hBi2 : s'.regs regBitsB2 = s.regs regBitsB2)
    (hGen : s'.arrs arrGen = s.arrs arrGen) (hK : s'.arrs arrK = s.arrs arrK)
    (hLF : s'.arrs arrLFlat = s.arrs arrLFlat) :
    (inv.transport hMono hId hT hH hBi2 hGen hK hLF).subgroup = inv.subgroup := rfl

/-! ### Stochastic Analysis of `forUpProg` under `runRandH` -/

/-- Unfolding equation for `forUpProg` under `runRandH`. -/
theorem runRandH_forUpProg_step {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) {regI regLim : ℕ} (hIL : regI ≠ regLim)
    (lim : RAMExpr) (body : RAMStmt) (s₀ : RAMState) (ω₀ : O.Ω) :
    let k := lim.eval s₀
    let s1 := (s₀.setReg regLim k).setReg regI 0
    (forUpProg regI regLim lim body).runRandH O s₀ ω₀ =
      (RAMStmt.runRandHLoop O
        (fun st ω => (body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O st ω)
        (.lt (.reg regI) (.reg regLim)) k s1 ω₀).bind fun (st, ω', c, q) =>
          PMF.pure (st, ω', 1 + lim.cost + (2 + (1 + c)), q) := by
  simp only [forUpProg_eq, runRandH_seq, runRandH_assign, runRandH_whileBound,
    RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg,
    RAMExpr.cost_add, PMF.pure_bind, RAMState.setReg_regs_ne _ hIL.symm,
    RAMState.setReg_regs_same, PMF.bind_bind]
  congr 1; funext ⟨st, ω', c, q⟩
  simp only [zero_add]

/-- Union-bound invariant preservation for `forUpProg` loops under `runRandH`. -/
theorem runRandH_forUpLoop_inv {G : Type} [Fintype G] [Nonempty G] {op : G → G → G}
    (O : RandHandleOracle G op) {regI regLim : ℕ} (hIL : regI ≠ regLim)
    (body : RAMStmt) (Inv : ℕ → RAMState → O.Ω → Prop)
    (err : ℕ → ENNReal) (L : ℕ)
    (hstep : ∀ i s ω, i < L → s.regs regI = i → s.regs regLim = L → Inv i s ω →
      (body.runRandH O s ω).toOuterMeasure
        {r | ¬ (r.1.regs regI = i ∧ r.1.regs regLim = L ∧
          Inv (i + 1) (r.1.setReg regI (i + 1)) r.2.1)} ≤ err i)
    (k m : ℕ) (hkm : m + k = L) (s : RAMState) (ω : O.Ω)
    (hI : s.regs regI = m) (hL : s.regs regLim = L) (hInv : Inv m s ω) :
    (RAMStmt.runRandHLoop O
        (fun st ω' => (body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O st ω')
        (.lt (.reg regI) (.reg regLim)) k s ω).toOuterMeasure
      {r | ¬ (r.1.regs regI = L ∧ r.1.regs regLim = L ∧ Inv L r.1 r.2.1)} ≤
      ∑ j ∈ Finset.range k, err (m + j) := by
  induction k generalizing m s ω with
  | zero =>
    have hmL : m = L := by omega
    subst hmL
    rw [runRandHLoop_zero, Finset.range_zero, Finset.sum_empty, PMF.toOuterMeasure_pure_apply]
    simp [hI, hL, hInv]
  | succ k ih =>
    have hmLt : m < L := by omega
    have hcond : (RAMExpr.lt (.reg regI) (.reg regLim)).eval s ≠ 0 := by
      simp [hI, hL, hmLt]
    rw [runRandHLoop_succ]
    rw [show (if (RAMExpr.lt (.reg regI) (.reg regLim)).eval s ≠ 0 then
        ((body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O s ω).bind
          fun (s₁, ω₁, c₁, q₁) =>
            (RAMStmt.runRandHLoop O
              (fun st ω' =>
                (body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O st ω')
              (.lt (.reg regI) (.reg regLim)) k s₁ ω₁).bind fun (s₂, ω₂, c₂, q₂) =>
                PMF.pure (s₂, ω₂, (RAMExpr.lt (.reg regI) (.reg regLim)).cost + c₁ + c₂, q₁ + q₂)
      else PMF.pure (s, ω, (RAMExpr.lt (.reg regI) (.reg regLim)).cost + 1, 0)) =
      ((body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O s ω).bind
        fun (s₁, ω₁, c₁, q₁) =>
          (RAMStmt.runRandHLoop O
            (fun st ω' => (body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O st ω')
            (.lt (.reg regI) (.reg regLim)) k s₁ ω₁).bind fun (s₂, ω₂, c₂, q₂) =>
              PMF.pure (s₂, ω₂, (RAMExpr.lt (.reg regI) (.reg regLim)).cost + c₁ + c₂, q₁ + q₂) by
      split_ifs; rfl]
    have hstep1 :
        ((body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O s ω).toOuterMeasure
          {r | ¬ (r.1.regs regI = m + 1 ∧ r.1.regs regLim = L ∧ Inv (m + 1) r.1 r.2.1)} ≤
          err m := by
      simp only [runRandH_seq, runRandH_assign, PMF.pure_bind]
      have hev : (body.runRandH O s ω).bind (fun x =>
          PMF.pure (x.1.setReg regI (RAMExpr.eval x.1 (.add (.reg regI) (.const 1))), x.2.1,
            x.2.2.1 + (1 + (RAMExpr.add (.reg regI) (.const 1)).cost), x.2.2.2 + 0)) =
          (body.runRandH O s ω).map fun x =>
            (x.1.setReg regI (x.1.regs regI + 1), x.2.1, x.2.2.1 + 4, x.2.2.2 + 0) := rfl
      rw [hev, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (μ := (body.runRandH O s ω).toOuterMeasure)
        fun r hr => ?_).trans (hstep m s ω hmLt hI hL hInv)
      intro ⟨hrI, hrL, hrInv⟩
      apply hr
      refine ⟨by simp [hrI], by rw [RAMState.setReg_regs_ne _ hIL.symm]; exact hrL, ?_⟩
      simpa [hrI] using hrInv
    have hfail := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
      ((body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O s ω)
      (fun (s₁, ω₁, c₁, q₁) =>
        (RAMStmt.runRandHLoop O
          (fun st ω' => (body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O st ω')
          (.lt (.reg regI) (.reg regLim)) k s₁ ω₁).bind fun (s₂, ω₂, c₂, q₂) =>
            PMF.pure (s₂, ω₂, (RAMExpr.lt (.reg regI) (.reg regLim)).cost + c₁ + c₂, q₁ + q₂))
      {r | r.1.regs regI = m + 1 ∧ r.1.regs regLim = L ∧ Inv (m + 1) r.1 r.2.1}
      {r | ¬ (r.1.regs regI = L ∧ r.1.regs regLim = L ∧ Inv L r.1 r.2.1)}
      (∑ j ∈ Finset.range k, err (m + 1 + j))
      (fun ⟨s₁, ω₁, c₁, q₁⟩ _ ⟨h1I, h1L, h1Inv⟩ => by
        have hm' : ((RAMStmt.runRandHLoop O
            (fun st ω' => (body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O st ω')
            (.lt (.reg regI) (.reg regLim)) k s₁ ω₁).bind fun (s₂, ω₂, c₂, q₂) =>
              PMF.pure (s₂, ω₂, (RAMExpr.lt (.reg regI) (.reg regLim)).cost + c₁ + c₂, q₁ + q₂)) =
            (RAMStmt.runRandHLoop O
              (fun st ω' =>
                (body.seq (.assign regI (.add (.reg regI) (.const 1)))).runRandH O st ω')
              (.lt (.reg regI) (.reg regLim)) k s₁ ω₁).map fun (s₂, ω₂, c₂, q₂) =>
                (s₂, ω₂, (RAMExpr.lt (.reg regI) (.reg regLim)).cost + c₁ + c₂, q₁ + q₂) := rfl
        dsimp only
        rw [hm', PMF.toOuterMeasure_map_apply]
        exact ih (m + 1) (by omega) s₁ ω₁ h1I h1L h1Inv)
    refine hfail.trans ?_
    have hsum : ∑ j ∈ Finset.range (k + 1), err (m + j) =
        err m + ∑ j ∈ Finset.range k, err (m + 1 + j) := by
      rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
      exact congrArg (err m + ·)
        (Finset.sum_congr rfl fun j _ => by rw [show m + (j + 1) = m + 1 + j by omega])
    rw [hsum]
    exact add_le_add_left hstep1 _


/-- Support-restricted monotonicity for `PMF.toOuterMeasure`. -/
theorem toOuterMeasure_le_of_support {α : Type*} (p : PMF α) {S T : Set α}
    (h : ∀ a ∈ p.support, a ∈ S → a ∈ T) :
    p.toOuterMeasure S ≤ p.toOuterMeasure T := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · by_cases hS : a ∈ S
    · simp [Set.indicator_of_mem hS, Set.indicator_of_mem (h a ha hS)]
    · simp [Set.indicator_of_notMem hS]
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [Set.indicator_apply, hz]


/-- Diamond-free FS-model stochastic handle oracle for `OnGroup inst` matching `op`. -/
abbrev fsOnGroupRandOracle {n : ℕ} [NeZero n] {op : Fin n → Fin n → Fin n}
    (inst : CommGroup (Fin n)) (hop : ∀ x y, inst.mul x y = op x y) :
    RandHandleOracle (OnGroup inst) (· * ·) where
  Ω := Unit
  mulStep _ h₁ h₂ := ((op ⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩
    ⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩).val, ())
  decode _ h := if hh : h < n then some ⟨⟨h, hh⟩⟩ else none
  decode_inj _ h₁ h₂ x hx₁ hx₂ := by
    split_ifs at hx₁ hx₂ with h1 h2
    have hEq := Option.some.inj (hx₁.trans hx₂.symm)
    exact congrArg (fun z : OnGroup inst => z.val.val) hEq
  mul_spec _ h₁ h₂ a b ha hb := by
    split_ifs at ha hb with h1 h2
    have ha' : (⟨⟨h₁, h1⟩⟩ : OnGroup inst) = a := Option.some.inj ha
    have hb' : (⟨⟨h₂, h2⟩⟩ : OnGroup inst) = b := Option.some.inj hb
    have hm1 : (⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = a.val := by
      rw [← ha']; exact Fin.ext (Nat.mod_eq_of_lt h1)
    have hm2 : (⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = b.val := by
      rw [← hb']; exact Fin.ext (Nat.mod_eq_of_lt h2)
    refine ⟨?_, fun _ _ h => h⟩
    dsimp only; rw [hm1, hm2, ← hop]
    simp only [(inst.mul a.val b.val).isLt, ↓reduceDIte, Option.some.injEq]
    exact OnGroup.ext (onGroup_mul_val inst a b).symm
  sampleStep _ x := (x.val.val, ())
  sampleQ := 0
  sample_spec _ x := ⟨by simp [x.val.isLt], fun _ _ h => h⟩

/-- Handle decoding formula for `fsOnGroupRandOracle`. -/
theorem fsOnGroupRandOracle_decode {n : ℕ} [NeZero n] {op : Fin n → Fin n → Fin n}
    (inst : CommGroup (Fin n)) (hop : ∀ x y, inst.mul x y = op x y) (h : ℕ) :
    (fsOnGroupRandOracle inst hop).decode () h = if hh : h < n then some ⟨⟨h, hh⟩⟩ else none :=
  rfl

private theorem runRandHLoop_fsOnGroup_eq {n : ℕ} [NeZero n] {op : Fin n → Fin n → Fin n}
    (inst : CommGroup (Fin n)) (hop : ∀ x y, inst.mul x y = op x y) {body : RAMStmt}
    (hbody : ∀ st, body.runRandH (fsOnGroupRandOracle inst hop) st () =
      body.runRandH (fsRandOracle op) st ())
    (cond : RAMExpr) (k : ℕ) (s : RAMState) :
    RAMStmt.runRandHLoop (fsOnGroupRandOracle inst hop)
        (fun st ω => body.runRandH (fsOnGroupRandOracle inst hop) st ω) cond k s () =
      RAMStmt.runRandHLoop (fsRandOracle op)
        (fun st ω => body.runRandH (fsRandOracle op) st ω) cond k s () := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [runRandHLoop_succ]
    split_ifs
    · rw [hbody s]
      congr 1; funext ⟨s₁, ⟨⟩, c₁, q₁⟩
      rw [ih s₁]
    · rfl

/-- `runRandH (fsOnGroupRandOracle inst hop)` agrees identically with `runRandH (fsRandOracle op)`
on every `.rand`-free program. -/
theorem runRandH_fsOnGroup_eq {n : ℕ} [NeZero n] {op : Fin n → Fin n → Fin n}
    (inst : CommGroup (Fin n)) (hop : ∀ x y, inst.mul x y = op x y)
    {p : RAMStmt} (hp : p.IsRandFree) (s : RAMState) :
    p.runRandH (fsOnGroupRandOracle inst hop) s () = p.runRandH (fsRandOracle op) s () := by
  induction p generalizing s with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [runRandH_seq, ih₁ hp.1 s]
    congr 1; funext ⟨st₁, ⟨⟩, c₁, q₁⟩
    rw [ih₂ hp.2 st₁]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [runRandH_ite]
    split_ifs
    · rw [ih₁ hp.1 s]
    · rw [ih₂ hp.2 s]
  | whileBound maxIter cond body ih =>
    simp only [runRandH_whileBound]
    rw [runRandHLoop_fsOnGroup_eq inst hop (fun st => ih hp st)]
  | rand _ _ => exact False.elim hp
  | oracleSample r =>
    simp only [runRandH_oracleSample, fsOnGroupRandOracle, fsRandOracle]
    have heq : (Probability.PMF.uniformOfFintype (OnGroup inst)).map (onGroupEquiv inst) =
        Probability.PMF.uniformOfFintype (Fin n) :=
      Probability.PMF.uniformOfFintype_map_equiv (onGroupEquiv inst)
    rw [← heq, PMF.map_comp]
    congr 1; funext x; simp [onGroupEquiv_apply]
  | oracleMul _ _ _ => rfl


end Papers.arxiv_2606_23162

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Kuznetsov, Pierre Sutra, Guillermo
   Toyos-Marfurt, "Pending Conflicts Make Progress Impossible", arXiv:2602.04013,
   https://arxiv.org/abs/2602.04013, DOI: https://doi.org/10.1016/j.ipl.2026.106668. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04013.Impossibility
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Impossibility of Conflict-Obstruction-Free Universal Constructions (Section 4)

Formalization of the linearizability bridge from general multi-shot read-write shared-memory
implementations (`RWImpl`) of binary consensus to single-shot COF consensus protocols
(`SolvesCOFConsensus`), yielding the implementation form of Theorem 6 (`th:no_quasi_cons`,
`main.tex` L1097–1099) and Corollary 7 (`cor:no_cof_univ`, `main.tex` L1123–1125) of Petr
Kuznetsov, Pierre Sutra, and Guillermo Toyos-Marfurt, *"Pending Conflicts Make Progress
Impossible"* (`arXiv:2602.04013`).

## Main definitions

* `Papers.arxiv_2602_04013.RWImpl.toConsensusProtocol`: single-shot binary consensus
  `Cslib.Distributed.SharedMemory.Protocol` induced by a multi-shot read-write implementation
  of `consensusObj`.

## Main results

* `Papers.arxiv_2602_04013.RWImpl.solvesCOFConsensus_toConsensusProtocol`: any linearizable,
  conflict-obstruction-free read-write implementation of `consensusObj` induces a single-shot
  protocol solving COF binary consensus (`SolvesCOFConsensus`).
* `Papers.arxiv_2602_04013.no_cof_consensus_impl`,
  `Papers.arxiv_2602_04013.no_cof_consensus_impl_of_card` (Theorem 6, `th:no_quasi_cons`,
  `main.tex` L1097–1099): no read-write shared-memory algorithm over three or more processes is
  both linearizable and conflict-obstruction-free for `consensusObj`.
* `Papers.arxiv_2602_04013.no_cof_universal_construction`,
  `Papers.arxiv_2602_04013.no_cof_universal_construction_of_card` (Corollary 7,
  `cor:no_cof_univ`, `main.tex` L1123–1125): no universal construction algorithm is
  conflict-obstruction-free in the read-write shared-memory model of three or more processes.
-/

public section

namespace Papers.arxiv_2602_04013

open Cslib
open Cslib.Distributed.SharedMemory
open Cslib.Distributed.ConcurrentObjects

/-! ### Linearizability safety lemmas for binary consensus -/

section LinearizabilitySafety

/-- Every response in a sequential consensus execution starting from `some d` equals `d`. -/
private theorem evalMachine_consensus_some {P O R Q : Type*} {obj : ObjSpec O R Q}
    (eO : O ≃ Bool) (eR : R ≃ Bool) (eQ : Q ≃ Option Bool)
    (hstep : ∀ o q, eQ (obj.step o q).1 = (consensusObj.step (eO o) (eQ q)).1 ∧
      eR (obj.step o q).2 = (consensusObj.step (eO o) (eQ q)).2)
    (d : Bool) :
    ∀ (st : Q) (L : History P (fun _ : Unit => O) (fun _ : Unit => R)),
      eQ st = some d →
      SeqSpec.evalMachine () (fun q o => obj.step o q) st L →
      ∀ p r, Event.resp p () r ∈ L → eR r = d := by
  intro st L hst hev
  match L with
  | [] => intro _ _ hm; exact False.elim (List.not_mem_nil hm)
  | [.inv _ _ _] =>
    intro _ _ hm
    have := List.mem_singleton.mp hm
    nomatch this
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim hev
  | .inv p₁ y₁ o :: .resp p₂ y₂ res :: rest =>
    obtain ⟨rfl, rfl, _, hres, hrest⟩ := hev
    dsimp only at hres
    have hst1 : eQ (obj.step o st).1 = some d := by
      rw [(hstep o st).1, hst]; rfl
    have hres_eq : eR res = d := by
      rw [← hres, (hstep o st).2, hst]; rfl
    intro p r hm
    rcases List.mem_cons.mp hm with hm1 | hm2
    · nomatch hm1
    · rcases List.mem_cons.mp hm2 with hm3 | hm4
      · injection hm3 with _ _ hr_eq
        subst hr_eq
        exact hres_eq
      · exact evalMachine_consensus_some eO eR eQ hstep d (obj.step o st).1 rest hst1 hrest p r hm4

/-- In any sequential consensus execution starting from `none`, all responses share a single
`eR`-value, and if any response `r` appears then some invocation in `S` proposed `eR r`. -/
private theorem evalMachine_consensus_none {P O R Q : Type*} {obj : ObjSpec O R Q}
    (eO : O ≃ Bool) (eR : R ≃ Bool) (eQ : Q ≃ Option Bool)
    (hstep : ∀ o q, eQ (obj.step o q).1 = (consensusObj.step (eO o) (eQ q)).1 ∧
      eR (obj.step o q).2 = (consensusObj.step (eO o) (eQ q)).2)
    {st : Q} (hst : eQ st = none)
    {S : History P (fun _ : Unit => O) (fun _ : Unit => R)}
    (hev : SeqSpec.evalMachine () (fun q o => obj.step o q) st S) :
    (∀ p₁ r₁ p₂ r₂, Event.resp p₁ () r₁ ∈ S → Event.resp p₂ () r₂ ∈ S → eR r₁ = eR r₂) ∧
    (∀ p r, Event.resp p () r ∈ S → ∃ q o, Event.inv q () o ∈ S ∧ eO o = eR r) := by
  match S with
  | [] =>
    exact ⟨fun _ _ _ _ hm => False.elim (List.not_mem_nil hm),
      fun _ _ hm => False.elim (List.not_mem_nil hm)⟩
  | [.inv _ _ _] =>
    exact ⟨(fun _ _ _ _ hm => by
        have h := List.mem_singleton.mp hm
        nomatch h),
      (fun _ _ hm => by
        have h := List.mem_singleton.mp hm
        nomatch h)⟩
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim hev
  | .inv p₀ y₀ o₀ :: .resp p₁ y₁ res₀ :: rest =>
    obtain ⟨rfl, rfl, _, hres₀, hrest⟩ := hev
    dsimp only at hres₀
    have hst1 : eQ (obj.step o₀ st).1 = some (eO o₀) := by
      rw [(hstep o₀ st).1, hst]; rfl
    have hres0_eq : eR res₀ = eO o₀ := by
      rw [← hres₀, (hstep o₀ st).2, hst]; rfl
    have hall : ∀ p r,
        Event.resp p () r ∈ (.inv p₀ () o₀ :: .resp p₁ () res₀ :: rest) → eR r = eO o₀ := by
      intro p r hm
      rcases List.mem_cons.mp hm with hm1 | hm2
      · nomatch hm1
      · rcases List.mem_cons.mp hm2 with hm3 | hm4
        · injection hm3 with _ _ hr_eq
          subst hr_eq
          exact hres0_eq
        · exact evalMachine_consensus_some eO eR eQ hstep (eO o₀) _ rest hst1 hrest p r hm4
    refine ⟨fun _ _ _ _ h₁ h₂ => (hall _ _ h₁).trans (hall _ _ h₂).symm, fun p r hr => ?_⟩
    exact ⟨p₀, o₀, List.mem_cons_self, (hall p r hr).symm⟩

/-- Every response event in a history survives `History.complete`. -/
private theorem mem_complete_of_mem_resp {P O R : Type*} [DecidableEq P]
    {H : History P (fun _ : Unit => O) (fun _ : Unit => R)} {p : P} {r : R}
    (hm : Event.resp p () r ∈ H) : Event.resp p () r ∈ History.complete H := by
  induction H with
  | nil => exact False.elim (List.not_mem_nil hm)
  | cons e rest ih =>
    cases e with
    | inv q x o =>
      rcases List.mem_cons.mp hm with h1 | h2
      · nomatch h1
      · simp only [History.complete]
        split
        · exact List.mem_cons_of_mem _ (ih h2)
        · exact ih h2
    | resp q x res =>
      simp only [History.complete]
      rcases List.mem_cons.mp hm with h1 | h2
      · exact h1 ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h2)

/-- Linearizability with respect to any sequential object isomorphic to `consensusObj` enforces
both Agreement and Validity on every concurrent history `H`. -/
private theorem consensus_linearizable_safety {P O R Q : Type*} [DecidableEq P]
    {obj : ObjSpec O R Q}
    (eO : O ≃ Bool) (eR : R ≃ Bool) (eQ : Q ≃ Option Bool)
    (hinit : eQ obj.init = none)
    (hstep : ∀ o q, eQ (obj.step o q).1 = (consensusObj.step (eO o) (eQ q)).1 ∧
      eR (obj.step o q).2 = (consensusObj.step (eO o) (eQ q)).2)
    {H : History P (fun _ : Unit => O) (fun _ : Unit => R)}
    (hlin : Cslib.Distributed.ConcurrentObjects.IsLinearizable (toSeqSpec P obj) H) :
    (∀ p₁ r₁ p₂ r₂, Event.resp p₁ () r₁ ∈ H → Event.resp p₂ () r₂ ∈ H → eR r₁ = eR r₂) ∧
    (∀ p r, Event.resp p () r ∈ H → ∃ q o, Event.inv q () o ∈ H ∧ eO o = eR r) := by
  obtain ⟨H', ⟨R_ext, hR_resp, hH'_eq, _⟩, S_seq, _, hLeg, hEq, _⟩ := hlin
  have hobj_S : History.objSubhistory S_seq () = S_seq :=
    History.objSubhistory_eq_self_of_forall_obj fun e _ => Subsingleton.elim e.obj ()
  have hev : SeqSpec.evalMachine () (fun q o => obj.step o q) obj.init S_seq := by
    have hmem := hLeg ()
    rw [hobj_S] at hmem
    exact (mem_toSeqSpec_allowed obj S_seq).mp hmem
  obtain ⟨hAgree_S, hValid_S⟩ := evalMachine_consensus_none eO eR eQ hstep hinit hev
  have hresp_to_S : ∀ p r, Event.resp p () r ∈ H → Event.resp p () r ∈ S_seq := by
    intro p r hm
    have hm_H' : Event.resp p () r ∈ H' := hH'_eq ▸ List.mem_append_left R_ext hm
    have hm_comp : Event.resp p () r ∈ History.complete H' := mem_complete_of_mem_resp hm_H'
    have hm_sub : Event.resp p () r ∈ History.procSubhistory (History.complete H') p :=
      List.mem_filter.mpr ⟨hm_comp, decide_eq_true rfl⟩
    rw [hEq p] at hm_sub
    exact (List.mem_filter.mp hm_sub).1
  refine ⟨fun p₁ r₁ p₂ r₂ h₁ h₂ =>
      hAgree_S p₁ r₁ p₂ r₂ (hresp_to_S p₁ r₁ h₁) (hresp_to_S p₂ r₂ h₂),
    fun p r hr => ?_⟩
  obtain ⟨q, o, hinv_S, heo⟩ := hValid_S p r (hresp_to_S p r hr)
  have hinv_sub : Event.inv q () o ∈ History.procSubhistory S_seq q :=
    List.mem_filter.mpr ⟨hinv_S, decide_eq_true rfl⟩
  rw [← hEq q] at hinv_sub
  have hinv_H' : Event.inv q () o ∈ H' :=
    History.mem_of_mem_complete (List.mem_filter.mp hinv_sub).1
  rw [hH'_eq] at hinv_H'
  rcases List.mem_append.mp hinv_H' with hinv_H | hinv_R
  · exact ⟨q, o, hinv_H, heo⟩
  · have htrue := hR_resp _ hinv_R
    simp only [Event.isResp_inv] at htrue
    exact Bool.noConfusion htrue

end LinearizabilitySafety

/-! ### Finite and infinite simulation bridge to `SolvesCOFConsensus` -/

section ImplBridgeAndCorollary

variable {P I S : Type*} {Val : I → Type*} {initMem : ∀ i, Val i}
  [DecidableEq P] [DecidableEq I]

/-- Single-shot binary consensus `Protocol` induced by a multi-shot read-write implementation
`impl` of binary consensus (`consensusObj`): each process initializes by invoking `propose(v)`
from its idle state and runs `impl`'s atomic register steps until `impl.ret` produces a response. -/
@[expose]
def RWImpl.toConsensusProtocol (impl : RWImpl P Val initMem Bool Bool S) :
    Protocol P (fun i => registerObj (initMem i)) S Bool where
  init p v := impl.onInvoke p (impl.initLocal p) v
  target := impl.target
  op := impl.regOp
  next := impl.next
  decideVal := impl.ret

/-- Transport an `RWImpl` of any sequential object isomorphic to `consensusObj` to a single-shot
binary consensus `Protocol`. -/
private def RWImpl.toConsensusProtocolOfEquiv {O R : Type*}
    (impl : RWImpl P Val initMem O R S) (eO : O ≃ Bool) (eR : R ≃ Bool) :
    Protocol P (fun i => registerObj (initMem i)) S Bool where
  init p v := impl.onInvoke p (impl.initLocal p) (eO.symm v)
  target := impl.target
  op := impl.regOp
  next := impl.next
  decideVal p s r := (impl.ret p s r).map eR

/-- Append a single valid transition to a finite execution `α : impl.FinExec`. -/
private theorem finExec_append {O R : Type*} {impl : RWImpl P Val initMem O R S}
    (α : impl.FinExec) (lbl : ImplLabel P O) (c_next : ImplConfig P Val O S)
    (htr : impl.StepTr (α.configs ⟨α.len, Nat.lt_succ_self α.len⟩) lbl c_next) :
    ∃ β : impl.FinExec,
      β.len = α.len + 1 ∧
      β.configs ⟨β.len, Nat.lt_succ_self β.len⟩ = c_next ∧
      β.history =
        α.history ++ impl.labelEvents (α.configs ⟨α.len, Nat.lt_succ_self α.len⟩) lbl := by
  let β : impl.FinExec :=
    { len := α.len + 1
      configs := fun i =>
        if hi : i.val ≤ α.len then α.configs ⟨i.val, Nat.lt_succ_of_le hi⟩ else c_next
      labels := fun i =>
        if hi : i.val < α.len then α.labels ⟨i.val, hi⟩ else lbl
      init_eq := by
        simp only [Nat.zero_le, ↓reduceDIte]
        exact α.init_eq
      valid := fun k => by
        by_cases hk : k.val < α.len
        · have hk_le : k.val ≤ α.len := Nat.le_of_lt hk
          have hk1_le : k.val + 1 ≤ α.len := hk
          simp only [Fin.val_castSucc, Fin.val_succ, hk, hk_le, hk1_le, ↓reduceDIte]
          exact α.valid ⟨k.val, hk⟩
        · have hkeq : k.val = α.len := by omega
          have hk_le : k.val ≤ α.len := by omega
          have hk1_not : ¬ k.val + 1 ≤ α.len := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hk, hk_le, hk1_not, ↓reduceDIte]
          have hfin : (⟨k.val, Nat.lt_succ_of_le hk_le⟩ : Fin (α.len + 1)) =
              ⟨α.len, Nat.lt_succ_self α.len⟩ := Fin.ext hkeq
          rw [hfin]
          exact htr }
  have hnot_le : ¬ α.len + 1 ≤ α.len := by omega
  refine ⟨β, rfl, ?_, ?_⟩
  · simp only [β, hnot_le, ↓reduceDIte]
  · have hsnoc := RWImpl.FinExec.history_snoc α β rfl
      (fun j => by
        have hj_le : j.val ≤ α.len := Nat.le_of_lt j.isLt
        simp only [β, hj_le, ↓reduceDIte]
        rfl)
      (fun j => by
        have hj_lt : j.val < α.len := j.isLt
        simp only [β, hj_lt, ↓reduceDIte])
    rw [hsnoc]
    have hnotlt : ¬ α.len < α.len := Nat.lt_irrefl α.len
    simp only [β, le_rfl, hnotlt, ↓reduceDIte]

/-- Finite simulation: any reachable configuration `c` of
`π = impl.toConsensusProtocolOfEquiv eO eR` is matched by a finite execution `α : impl.FinExec`
whose history records every decision in `c` and only invocations matching `inp`. -/
private theorem finite_sim_of_impl {O R : Type*} (impl : RWImpl P Val initMem O R S)
    (eO : O ≃ Bool) (eR : R ≃ Bool)
    (inp : P → Bool) (ps : List P) (c : Config P Val S Bool)
    (hmtr : (impl.toConsensusProtocolOfEquiv eO eR).lts.MTr
      ((impl.toConsensusProtocolOfEquiv eO eR).initConfig inp) ps c) :
    ∃ α : impl.FinExec,
      (∀ p v, (c.proc p).decided = some v → ∃ r, Event.resp p () r ∈ α.history ∧ eR r = v) ∧
      (∀ q o, Event.inv q () o ∈ α.history → eO o = inp q) := by
  let π := impl.toConsensusProtocolOfEquiv eO eR
  let SimInv (c_cur : Config P Val S Bool) (α : impl.FinExec) : Prop :=
    let cfg := α.configs ⟨α.len, Nat.lt_succ_self α.len⟩
    cfg.mem = c_cur.mem ∧
    (∀ p,
      ((cfg.proc p).pending = none ∧ (cfg.proc p).opCount = 0 ∧
        (cfg.proc p).localState = impl.initLocal p ∧
        c_cur.proc p = (π.initConfig inp).proc p) ∨
      ((cfg.proc p).pending = some (eO.symm (inp p)) ∧ (cfg.proc p).opCount = 0 ∧
        (cfg.proc p).localState = (c_cur.proc p).state ∧ (c_cur.proc p).decided = none) ∨
      ((cfg.proc p).pending = none ∧ (cfg.proc p).opCount = 1 ∧
        ∃ v r, (c_cur.proc p).decided = some v ∧ Event.resp p () r ∈ α.history ∧ eR r = v)) ∧
    (∀ q o, Event.inv q () o ∈ α.history → eO o = inp q)
  have hsim_step : ∀ {c₁ c₂ : Config P Val S Bool} {p : P} {α : impl.FinExec},
      SimInv c₁ α → π.lts.Tr c₁ p c₂ → ∃ β : impl.FinExec, SimInv c₂ β := by
    intro c₁ c₂ p α ⟨hmem, hprocs, hinv_hist⟩ ⟨hp_act, hstep_eq⟩
    have hex_invoked : ∃ α₁ : impl.FinExec,
        SimInv c₁ α₁ ∧
        ((α₁.configs ⟨α₁.len, Nat.lt_succ_self α₁.len⟩).proc p).pending =
          some (eO.symm (inp p)) ∧
        ((α₁.configs ⟨α₁.len, Nat.lt_succ_self α₁.len⟩).proc p).opCount = 0 ∧
        ((α₁.configs ⟨α₁.len, Nat.lt_succ_self α₁.len⟩).proc p).localState =
          (c₁.proc p).state := by
      rcases hprocs p with ⟨hp_pend, hp_cnt, hp_loc, hp_init⟩ |
          ⟨hp_pend, hp_cnt, hp_loc, _⟩ |
          ⟨_, _, v, _, hv_dec, _, _⟩
      · let cfg := α.configs ⟨α.len, Nat.lt_succ_self α.len⟩
        let c_inv : ImplConfig P Val O S :=
          { mem := cfg.mem
            proc := Function.update cfg.proc p
              { localState := impl.onInvoke p (cfg.proc p).localState (eO.symm (inp p))
                pending := some (eO.symm (inp p))
                opCount := (cfg.proc p).opCount } }
        have htr_inv : impl.StepTr cfg (.invoke p (eO.symm (inp p))) c_inv := ⟨hp_pend, rfl⟩
        obtain ⟨α₁, _, hcfg₁, hhist₁⟩ :=
          finExec_append α (.invoke p (eO.symm (inp p))) c_inv htr_inv
        have hloc₁ : (c_inv.proc p).localState = (c₁.proc p).state := by
          dsimp only [c_inv, cfg]
          simp only [Function.update_self, hp_loc, hp_init, Protocol.initConfig, π,
            RWImpl.toConsensusProtocolOfEquiv]
        refine ⟨α₁, ⟨?_, fun q => ?_, fun q o hq => ?_⟩, ?_, ?_, ?_⟩
        · rw [hcfg₁]; exact hmem
        · rw [hcfg₁]
          rcases eq_or_ne q p with rfl | hqp
          · refine Or.inr (Or.inl ⟨?_, ?_, hloc₁, hp_act⟩)
            · simp only [c_inv, Function.update_self]
            · dsimp only [c_inv, cfg]; simp only [Function.update_self, hp_cnt]
          · simp only [c_inv, Function.update_of_ne hqp]
            rcases hprocs q with h | h | ⟨h1, h2, v, r, h3, h4, h5⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨h1, h2, v, r, h3,
                hhist₁ ▸ List.mem_append_left _ h4, h5⟩)
        · rw [hhist₁] at hq
          rcases List.mem_append.mp hq with hq_old | hq_new
          · exact hinv_hist q o hq_old
          · simp only [RWImpl.labelEvents_invoke, List.mem_singleton] at hq_new
            injection hq_new with hqp _ hqo
            subst hqp
            cases hqo
            exact eO.apply_symm_apply (inp q)
        · rw [hcfg₁]; simp only [c_inv, Function.update_self]
        · rw [hcfg₁]; dsimp only [c_inv, cfg]; simp only [Function.update_self, hp_cnt]
        · rw [hcfg₁]; exact hloc₁
      · exact ⟨α, ⟨hmem, hprocs, hinv_hist⟩, hp_pend, hp_cnt, hp_loc⟩
      · rw [Config.Active] at hp_act
        exact absurd (hp_act.symm.trans hv_dec) (by simp)
    obtain ⟨α₁, ⟨hmem₁, hprocs₁, hinv₁⟩, hp_pend₁, hp_cnt₁, hp_loc₁⟩ := hex_invoked
    let cfg₁ := α₁.configs ⟨α₁.len, Nat.lt_succ_self α₁.len⟩
    have htr_step : impl.StepTr cfg₁ (.step p) (impl.applyStep p cfg₁).1 :=
      ⟨by dsimp only [cfg₁]; simp only [hp_pend₁, Option.isSome_some], rfl⟩
    obtain ⟨β, _, hcfgβ, hhistβ⟩ := finExec_append α₁ (.step p) (impl.applyStep p cfg₁).1 htr_step
    have hstep_c₂ : c₂ = π.step p c₁ := hstep_eq.symm
    let s := (c₁.proc p).state
    let i := impl.target p s
    let res := (registerObj (initMem i)).step (impl.regOp p s) (c₁.mem i)
    have happly_eq : impl.applyStep p cfg₁ =
        ({ mem := Function.update c₁.mem i res.1
           proc := Function.update cfg₁.proc p
             (match impl.ret p s res.2 with
              | none => { localState := impl.next p s res.2
                          pending := some (eO.symm (inp p))
                          opCount := 0 }
              | some _ => { localState := impl.next p s res.2
                            pending := none
                            opCount := 1 }) },
         impl.ret p s res.2) := by
      have hpend_c : (cfg₁.proc p).pending = some (eO.symm (inp p)) := hp_pend₁
      have hloc_c : (cfg₁.proc p).localState = s := hp_loc₁
      have hcnt_c : (cfg₁.proc p).opCount = 0 := hp_cnt₁
      have hmem_c : cfg₁.mem = c₁.mem := hmem₁
      rw [impl.applyStep_of_pending_some p hpend_c]
      simp only [hcnt_c, hmem_c, i, res]
      rw [hloc_c]
      rfl
    have hπ_eq : c₂ =
        { mem := Function.update c₁.mem i res.1
          proc := Function.update c₁.proc p
            { state := impl.next p s res.2
              decided := (impl.ret p s res.2).map eR } } := by
      rw [hstep_c₂, π.step_of_active hp_act]
      rfl
    refine ⟨β, ?_, fun q => ?_, fun q o hq => ?_⟩
    · rw [hcfgβ, happly_eq, hπ_eq]
    · rw [hcfgβ, happly_eq, hπ_eq]
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self]
        cases hret : impl.ret p s res.2 with
        | none =>
          exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        | some r =>
          refine Or.inr (Or.inr ⟨rfl, rfl, eR r, r, rfl, ?_, rfl⟩)
          rw [hhistβ]
          refine List.mem_append_right _ ?_
          have hcfg_eq : α₁.configs ⟨α₁.len, Nat.lt_succ_self α₁.len⟩ = cfg₁ := rfl
          rw [hcfg_eq]
          rw [impl.labelEvents_step_some cfg₁ p (by rw [happly_eq]; exact hret)]
          exact List.mem_singleton_self _
      · simp only [Function.update_of_ne hpq.symm]
        rcases hprocs₁ q with h | h | ⟨h1, h2, v, r, h3, h4, h5⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h1, h2, v, r, h3, hhistβ ▸ List.mem_append_left _ h4, h5⟩)
    · rw [hhistβ] at hq
      rcases List.mem_append.mp hq with hq_old | hq_new
      · exact hinv₁ q o hq_old
      · exact False.elim (impl.not_inv_mem_labelEvents_step _ p q o hq_new)
  let α₀ : impl.FinExec :=
    { len := 0
      configs := fun _ => impl.initConfig
      labels := fun i => Fin.elim0 i
      init_eq := rfl
      valid := fun i => Fin.elim0 i }
  have hsim₀ : SimInv (π.initConfig inp) α₀ := by
    refine ⟨rfl, fun p => Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun q o h => ?_⟩
    rw [α₀.history_of_len_zero rfl] at h
    exact False.elim (List.not_mem_nil h)
  have hind_mtr : ∀ {c₁ c₂ : Config P Val S Bool} {qs : List P},
      π.lts.MTr c₁ qs c₂ → ∀ α, SimInv c₁ α → ∃ β, SimInv c₂ β := by
    intro c₁ c₂ qs h
    induction h with
    | refl => intro α hα; exact ⟨α, hα⟩
    | stepL htr _ ih =>
      intro α hα
      obtain ⟨α', hα'⟩ := hsim_step hα htr
      exact ih α' hα'
  obtain ⟨α, _, hprocs, hinv_h⟩ := hind_mtr hmtr α₀ hsim₀
  refine ⟨α, fun p v hdec => ?_, hinv_h⟩
  rcases hprocs p with ⟨_, _, _, hinit_p⟩ | ⟨_, _, _, hnone⟩ | ⟨_, _, v', r, hv', hmem_r, heR⟩
  · rw [hinit_p] at hdec; simp only [Protocol.initConfig, reduceCtorEq] at hdec
  · exact absurd (hnone.symm.trans hdec) (by simp)
  · have hv_eq : v' = v := Option.some.inj (hv'.symm.trans hdec)
    exact ⟨r, hmem_r, heR.trans hv_eq⟩

/-- Generalized bridge: any linearizable, conflict-obstruction-free read-write implementation
`impl` of a sequential object `obj` isomorphic to `consensusObj` yields a single-shot `Protocol`
satisfying `SolvesCOFConsensus`. -/
private theorem solvesCOFConsensus_of_impl_equiv {O R Q : Type*} {obj : ObjSpec O R Q}
    (impl : RWImpl P Val initMem O R S)
    (eO : O ≃ Bool) (eR : R ≃ Bool) (eQ : Q ≃ Option Bool)
    (hinit : eQ obj.init = none)
    (hstep : ∀ o q, eQ (obj.step o q).1 = (consensusObj.step (eO o) (eQ q)).1 ∧
      eR (obj.step o q).2 = (consensusObj.step (eO o) (eQ q)).2)
    (hlin : impl.IsLinearizable obj) (hcof : impl.IsConflictObstructionFree obj) :
    SolvesCOFConsensus (impl.toConsensusProtocolOfEquiv eO eR) := by
  let π := impl.toConsensusProtocolOfEquiv eO eR
  refine ⟨?_, ?_, ?_⟩
  · -- Agreement from `consensus_linearizable_safety`.
    rintro inp c ⟨ps, hmtr⟩ v₁ v₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    obtain ⟨α, hdec_hist, _⟩ := finite_sim_of_impl impl eO eR inp ps c hmtr
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := hdec_hist p₁ v₁ hp₁
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := hdec_hist p₂ v₂ hp₂
    have hsafe := consensus_linearizable_safety eO eR eQ hinit hstep (hlin α)
    rw [← hr₁_eq, ← hr₂_eq]
    exact hsafe.1 p₁ r₁ p₂ r₂ hr₁_mem hr₂_mem
  · -- Validity from `consensus_linearizable_safety`.
    rintro inp c v ⟨ps, hmtr⟩ ⟨p, hp⟩
    obtain ⟨α, hdec_hist, hinv_hist⟩ := finite_sim_of_impl impl eO eR inp ps c hmtr
    obtain ⟨r, hr_mem, hr_eq⟩ := hdec_hist p v hp
    have hsafe := consensus_linearizable_safety eO eR eQ hinit hstep (hlin α)
    obtain ⟨q, o, hinv_mem, heo⟩ := hsafe.2 p r hr_mem
    exact ⟨q, (hinv_hist q o hinv_mem).symm.trans (heo.trans hr_eq)⟩
  · -- COF Termination via just-in-time infinite execution simulation in `impl.InfiniteExec`.
    classical
    intro inp sched p hinf ⟨K, hK⟩
    by_contra hall_act
    push Not at hall_act
    have hex_act : ∀ M, ∃ k ≥ M, (execAt π (π.initConfig inp) sched k).Active (sched k) := by
      intro M
      obtain ⟨k, hk, hkp⟩ := hinf M
      exact ⟨k, hk, hkp.symm ▸ hall_act k⟩
    let actIdx : ℕ → ℕ := Nat.rec (Nat.find (hex_act 0)) fun _ prev =>
      Nat.find (hex_act (prev + 1))
    have hactIdx_spec : ∀ m, (execAt π (π.initConfig inp) sched (actIdx m)).Active
        (sched (actIdx m)) := by
      intro m
      cases m with
      | zero => exact (Nat.find_spec (hex_act 0)).2
      | succ m' => exact (Nat.find_spec (hex_act (actIdx m' + 1))).2
    have hactIdx_step : ∀ m, actIdx m < actIdx (m + 1) := fun m => by
      have hge : actIdx m + 1 ≤ Nat.find (hex_act (actIdx m + 1)) :=
        (Nat.find_spec (hex_act (actIdx m + 1))).1
      exact Nat.lt_of_succ_le hge
    have hactIdx_mono : ∀ m₁ m₂, m₁ < m₂ → actIdx m₁ < actIdx m₂ := by
      intro m₁ m₂ hlt
      induction m₂ with
      | zero => omega
      | succ m ih =>
        by_cases h : m₁ < m
        · exact Nat.lt_trans (ih h) (hactIdx_step m)
        · have heq : m₁ = m := by omega
          subst heq
          exact hactIdx_step m₁
    have hactIdx_ge : ∀ m, m ≤ actIdx m := by
      intro m
      induction m with
      | zero => omega
      | succ m ih => have := hactIdx_step m; omega
    have hconst_between : ∀ a b, (∀ t, a ≤ t → t < b →
        ¬ (execAt π (π.initConfig inp) sched t).Active (sched t)) →
        a ≤ b → execAt π (π.initConfig inp) sched b = execAt π (π.initConfig inp) sched a := by
      intro a b hno hab
      induction b, hab using Nat.le_induction with
      | base => rfl
      | succ u hau ih =>
        rw [execAt_succ, π.step_of_not_active (hno u hau (Nat.lt_succ_self u))]
        exact ih (fun t ht1 ht2 => hno t ht1 (by omega))
    let asched : ℕ → P := fun m => sched (actIdx m)
    have hexec_eq : ∀ m,
        execAt π (π.initConfig inp) asched m = execAt π (π.initConfig inp) sched (actIdx m) := by
      intro m
      induction m with
      | zero =>
        symm
        exact hconst_between 0 (actIdx 0)
          (fun t _ hlt ha => Nat.find_min (hex_act 0) hlt ⟨Nat.zero_le t, ha⟩) (Nat.zero_le _)
      | succ m ih =>
        rw [execAt_succ, ih]
        have hstep_eq : π.step (asched m) (execAt π (π.initConfig inp) sched (actIdx m)) =
            execAt π (π.initConfig inp) sched (actIdx m + 1) := rfl
        rw [hstep_eq]
        symm
        exact hconst_between (actIdx m + 1) (actIdx (m + 1))
          (fun t ht1 ht2 ha => Nat.find_min (hex_act (actIdx m + 1)) ht2 ⟨ht1, ha⟩)
          (hactIdx_step m)
    have ha_act : ∀ m, (execAt π (π.initConfig inp) asched m).Active (asched m) := fun m => by
      rw [hexec_eq m]; exact hactIdx_spec m
    have ha_p_act : ∀ m, (execAt π (π.initConfig inp) asched m).Active p := fun m => by
      rw [hexec_eq m]; exact hall_act (actIdx m)
    have hmem_range : ∀ k, (execAt π (π.initConfig inp) sched k).Active (sched k) →
        ∃ m, actIdx m = k := by
      intro k hk_act
      have hex_ge : ∃ m : ℕ, k ≤ actIdx m := ⟨k, hactIdx_ge k⟩
      let m := @Nat.find (fun m => k ≤ actIdx m) (fun m => Nat.decLe k (actIdx m)) hex_ge
      have hm_ge : k ≤ actIdx m :=
        @Nat.find_spec (fun m => k ≤ actIdx m) (fun m => Nat.decLe k (actIdx m)) hex_ge
      refine ⟨m, ?_⟩
      by_contra hne
      have hlt : k < actIdx m := by omega
      cases hm_eq : m with
      | zero =>
        rw [hm_eq] at hlt
        exact Nat.find_min (hex_act 0) hlt ⟨Nat.zero_le k, hk_act⟩
      | succ m' =>
        have hlt_m :
            m' < @Nat.find (fun m => k ≤ actIdx m) (fun m => Nat.decLe k (actIdx m)) hex_ge := by
          change m' < m; omega
        have hprev_lt : actIdx m' < k :=
          not_le.mp (@Nat.find_min (fun m => k ≤ actIdx m)
            (fun m => Nat.decLe k (actIdx m)) hex_ge _ hlt_m)
        rw [hm_eq] at hlt
        exact Nat.find_min (hex_act (actIdx m' + 1)) hlt ⟨by omega, hk_act⟩
    have ha_p_inf : ∀ M, ∃ m ≥ M, asched m = p := by
      intro M
      obtain ⟨k, hk, hkp⟩ := hinf (actIdx M)
      obtain ⟨m, hm⟩ := hmem_range k (hkp.symm ▸ hall_act k)
      have hm_ge : M ≤ m := by
        by_contra hlt
        have := hactIdx_mono m M (not_le.mp hlt)
        omega
      exact ⟨m, hm_ge, by simp only [asched, hm, hkp]⟩
    -- Each step `m` expands to `[invoke, step]` if `isFirst m`, else `[step]`.
    let isFirst (m : ℕ) : Bool := (List.range m).all fun j => decide (asched j ≠ asched m)
    have isFirst_true_iff : ∀ m, isFirst m = true ↔ ∀ j < m, asched j ≠ asched m := fun m => by
      simp only [isFirst, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    have isFirst_false_iff : ∀ m, isFirst m = false ↔ ∃ j < m, asched j = asched m := fun m => by
      rw [← Bool.not_eq_true, isFirst_true_iff]
      push Not
      rfl
    let offset : ℕ → ℕ := Nat.rec 0 fun m acc => acc + if isFirst m then 2 else 1
    have hoffset_succ : ∀ m, offset (m + 1) = offset m + if isFirst m then 2 else 1 := fun _ => rfl
    have hoffset_strict : ∀ m, offset m < offset (m + 1) := fun m => by
      rw [hoffset_succ]
      cases isFirst m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hoffset_mono : ∀ m₁ m₂, m₁ < m₂ → offset m₁ < offset m₂ := by
      intro m₁ m₂ hlt
      induction m₂ with
      | zero => omega
      | succ m ih =>
        by_cases h : m₁ < m
        · exact Nat.lt_trans (ih h) (hoffset_strict m)
        · have heq : m₁ = m := by omega
          subst heq
          exact hoffset_strict m₁
    have hoffset_ge : ∀ m, m ≤ offset m := by
      intro m
      induction m with
      | zero => omega
      | succ m ih => have := hoffset_strict m; omega
    let blockCfg (m : ℕ) : ImplConfig P Val O S :=
      let c := execAt π (π.initConfig inp) asched m
      { mem := c.mem
        proc := fun q =>
          if ∃ j < m, asched j = q then
            match (c.proc q).decided with
            | none => { localState := (c.proc q).state
                        pending := some (eO.symm (inp q))
                        opCount := 0 }
            | some _ => { localState := (c.proc q).state
                          pending := none
                          opCount := 1 }
          else
            { localState := impl.initLocal q, pending := none, opCount := 0 } }
    let invMidCfg (m : ℕ) : ImplConfig P Val O S :=
      let bc := blockCfg m
      let q := asched m
      { mem := bc.mem
        proc := Function.update bc.proc q
          { localState := impl.onInvoke q (bc.proc q).localState (eO.symm (inp q))
            pending := some (eO.symm (inp q))
            opCount := (bc.proc q).opCount } }
    have hex_blk : ∀ n, ∃ m, n < offset (m + 1) := fun n =>
      ⟨n, Nat.lt_of_le_of_lt (hoffset_ge n) (hoffset_strict n)⟩
    let blkOf (n : ℕ) : ℕ :=
      @Nat.find (fun m => n < offset (m + 1)) (fun m => Nat.decLt n (offset (m + 1))) (hex_blk n)
    have hblkOf_lt : ∀ n, n < offset (blkOf n + 1) := fun n =>
      @Nat.find_spec (fun m => n < offset (m + 1)) (fun m => Nat.decLt n (offset (m + 1)))
        (hex_blk n)
    have hblkOf_ge : ∀ n, offset (blkOf n) ≤ n := by
      intro n
      cases hm : blkOf n with
      | zero => exact Nat.zero_le n
      | succ m' =>
        have hlt_b : m' < @Nat.find (fun m => n < offset (m + 1))
            (fun m => Nat.decLt n (offset (m + 1))) (hex_blk n) := by
          change m' < blkOf n; omega
        have hmin : ¬ n < offset (m' + 1) :=
          @Nat.find_min (fun m => n < offset (m + 1)) (fun m => Nat.decLt n (offset (m + 1)))
            (hex_blk n) m' hlt_b
        exact not_lt.mp hmin
    have hblkOf_unique : ∀ n m, offset m ≤ n → n < offset (m + 1) → blkOf n = m := by
      intro n m hge hlt
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have hlt_b := hblkOf_lt n
        by_cases heq : blkOf n + 1 = m
        · rw [heq] at hlt_b; omega
        · have := hoffset_mono (blkOf n + 1) m (by omega); omega
      · exact @Nat.find_min (fun m => n < offset (m + 1)) (fun m => Nat.decLt n (offset (m + 1)))
          (hex_blk n) m h2 hlt
    let infCfg (n : ℕ) : ImplConfig P Val O S :=
      if @Decidable.decide (n = offset (blkOf n)) (Nat.decEq n (offset (blkOf n))) then
        blockCfg (blkOf n)
      else invMidCfg (blkOf n)
    let infLbl (n : ℕ) : ImplLabel P O :=
      if isFirst (blkOf n) then
        if @Decidable.decide (n = offset (blkOf n)) (Nat.decEq n (offset (blkOf n))) then
          .invoke (asched (blkOf n)) (eO.symm (inp (asched (blkOf n))))
        else .step (asched (blkOf n))
      else .step (asched (blkOf n))
    have hinfCfg_eq : ∀ n m, blkOf n = m → n = offset m → infCfg n = blockCfg m := by
      intro n m hb heq
      dsimp only [infCfg]
      rw [hb, heq]
      simp only [decide_true, ↓reduceIte]
    have hinfCfg_ne : ∀ n m, blkOf n = m → n ≠ offset m → infCfg n = invMidCfg m := by
      intro n m hb hne
      dsimp only [infCfg]
      rw [hb]
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hinfLbl_first_eq : ∀ n m, blkOf n = m → isFirst m = true → n = offset m →
        infLbl n = .invoke (asched m) (eO.symm (inp (asched m))) := by
      intro n m hb hf heq
      dsimp only [infLbl]
      rw [hb, hf, heq]
      simp only [decide_true, ↓reduceIte]
    have hinfLbl_first_ne : ∀ n m, blkOf n = m → isFirst m = true → n ≠ offset m →
        infLbl n = .step (asched m) := by
      intro n m hb hf hne
      dsimp only [infLbl]
      rw [hb, hf]
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hinfLbl_not_first : ∀ n m, blkOf n = m → isFirst m = false →
        infLbl n = .step (asched m) := by
      intro n m hb hf
      dsimp only [infLbl]
      rw [hb, hf]
      simp only [Bool.false_eq_true, ↓reduceIte]
    have hstep_to_next : ∀ m,
        let c_pre := if isFirst m then invMidCfg m else blockCfg m
        impl.StepTr c_pre (.step (asched m)) (blockCfg (m + 1)) := by
      intro m
      dsimp only
      let q := asched m
      let c := execAt π (π.initConfig inp) asched m
      have hq_act : c.Active q := ha_act m
      have hq_dec_none : ((execAt π (π.initConfig inp) asched m).proc (asched m)).decided = none :=
        hq_act
      have hpre_mem : (if isFirst m then invMidCfg m else blockCfg m).mem = c.mem := by
        cases isFirst m <;> rfl
      have hpre_q : (if isFirst m then invMidCfg m else blockCfg m).proc q =
          { localState := (c.proc q).state
            pending := some (eO.symm (inp q))
            opCount := 0 } := by
        cases hf : isFirst m with
        | true =>
          have hno_prev : ¬ ∃ j < m, asched j = q := by
            have h := (isFirst_true_iff m).mp hf
            rintro ⟨j, hj, hjeq⟩
            exact h j hj hjeq
          have hinit_q : c.proc q = (π.initConfig inp).proc q := by
            have haux : ∀ k ≤ m, (execAt π (π.initConfig inp) asched k).proc q =
                (π.initConfig inp).proc q := by
              intro k hk
              induction k with
              | zero => rfl
              | succ j ih =>
                rw [execAt_succ,
                  π.step_proc_of_ne _ (fun heq => hno_prev ⟨j, by omega, heq.symm⟩)]
                exact ih (by omega)
            exact haux m le_rfl
          simp only [↓reduceIte, invMidCfg, blockCfg, q, Function.update_self, hno_prev, hinit_q,
            Protocol.initConfig, π, RWImpl.toConsensusProtocolOfEquiv]
        | false =>
          have hex_prev : ∃ j < m, asched j = q := (isFirst_false_iff m).mp hf
          simp only [Bool.false_eq_true, ↓reduceIte, blockCfg, q, hex_prev, hq_dec_none, c]
      have hpre_ne : ∀ r, r ≠ q →
          (if isFirst m then invMidCfg m else blockCfg m).proc r = (blockCfg m).proc r := by
        intro r hrq
        cases isFirst m with
        | true => exact Function.update_of_ne hrq _ _
        | false => rfl
      refine ⟨?_, ?_⟩
      · change ((if isFirst m then invMidCfg m else blockCfg m).proc q).pending.isSome = true
        rw [hpre_q]
        rfl
      · have hpend_pre :
            ((if isFirst m then invMidCfg m else blockCfg m).proc q).pending =
              some (eO.symm (inp q)) := by
          rw [hpre_q]
        have happly_pre := impl.applyStep_of_pending_some q hpend_pre
        refine ImplConfig.ext (funext fun i_reg => ?_) (funext fun r => ?_)
        · change (blockCfg (m + 1)).mem i_reg = (impl.applyStep q _).1.mem i_reg
          rw [happly_pre]
          dsimp only
          rw [hpre_q, hpre_mem]
          change (π.step q c).mem i_reg = _
          rw [π.step_of_active hq_act]
          rfl
        · change (blockCfg (m + 1)).proc r = (impl.applyStep q _).1.proc r
          rw [happly_pre]
          dsimp only
          rw [hpre_q, hpre_mem]
          rcases eq_or_ne r q with hr_eq | hrq
          · subst hr_eq
            dsimp only
            rw [Function.update_self]
            simp only [blockCfg, execAt_succ]
            have hex_succ : ∃ j < m + 1, asched j = q := ⟨m, Nat.lt_succ_self m, rfl⟩
            simp only [hex_succ, ↓reduceIte]
            change (match ((π.step q c).proc q).decided with | none => _ | some _ => _) =
              match impl.ret q (c.proc q).state _ with | none => _ | some _ => _
            rw [π.step_of_active hq_act]
            simp only [Function.update_self, π, RWImpl.toConsensusProtocolOfEquiv]
            cases impl.ret q (c.proc q).state
                ((registerObj (initMem (impl.target q (c.proc q).state))).step
                  (impl.regOp q (c.proc q).state)
                  (c.mem (impl.target q (c.proc q).state))).2 <;> rfl
          · dsimp only
            rw [Function.update_of_ne hrq, hpre_ne r hrq]
            have hstep_r :
                (execAt π (π.initConfig inp) asched (m + 1)).proc r =
                  (execAt π (π.initConfig inp) asched m).proc r :=
              π.step_proc_of_ne c hrq
            have hex_iff : (∃ j < m + 1, asched j = r) ↔ (∃ j < m, asched j = r) := by
              constructor
              · rintro ⟨j, hj, hjeq⟩
                have hjm : j ≠ m := fun h => hrq (hjeq.symm.trans (congrArg asched h))
                exact ⟨j, by omega, hjeq⟩
              · rintro ⟨j, hj, hjeq⟩
                exact ⟨j, by omega, hjeq⟩
            simp only [blockCfg, hstep_r, hex_iff]
    let α : impl.InfiniteExec :=
      { configs := infCfg
        labels := infLbl
        init_eq := by
          have hb0 : blkOf 0 = 0 := hblkOf_unique 0 0 le_rfl (hoffset_strict 0)
          rw [hinfCfg_eq 0 0 hb0 rfl]
          exact ImplConfig.ext rfl (funext fun r => by
            simp only [blockCfg, Nat.not_lt_zero, false_and, exists_false, ↓reduceIte,
              RWImpl.initConfig_proc])
        valid := fun n => by
          let m := blkOf n
          have hge : offset m ≤ n := hblkOf_ge n
          have hlt : n < offset (m + 1) := hblkOf_lt n
          have hstep_off : offset (m + 1) = offset m + if isFirst m then 2 else 1 := rfl
          cases hf : isFirst m with
          | true =>
            simp only [hf, ↓reduceIte] at hstep_off
            by_cases hne : n = offset m
            · have hb1 : blkOf (n + 1) = m := hblkOf_unique (n + 1) m (by omega) (by omega)
              have hne1 : n + 1 ≠ offset m := by omega
              have hno_prev : ¬ ∃ j < m, asched j = asched m := by
                have h := (isFirst_true_iff m).mp hf
                rintro ⟨j, hj, hjeq⟩
                exact h j hj hjeq
              rw [hinfCfg_eq n m rfl hne, hinfLbl_first_eq n m rfl hf hne,
                hinfCfg_ne (n + 1) m hb1 hne1]
              refine ⟨?_, rfl⟩
              simp only [blockCfg, hno_prev, ↓reduceIte]
            · have hneq1 : n = offset m + 1 := by omega
              have hb1 : blkOf (n + 1) = m + 1 :=
                hblkOf_unique (n + 1) (m + 1) (by omega)
                  (Nat.lt_of_le_of_lt (by omega) (hoffset_strict (m + 1)))
              have heq1 : n + 1 = offset (m + 1) := by omega
              have hst := hstep_to_next m
              simp only [hf, ↓reduceIte] at hst
              rw [hinfCfg_ne n m rfl hne, hinfLbl_first_ne n m rfl hf hne,
                hinfCfg_eq (n + 1) (m + 1) hb1 heq1]
              exact hst
          | false =>
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep_off
            have hne : n = offset m := by omega
            have hb1 : blkOf (n + 1) = m + 1 :=
              hblkOf_unique (n + 1) (m + 1) (by omega)
                (Nat.lt_of_le_of_lt (by omega) (hoffset_strict (m + 1)))
            have heq1 : n + 1 = offset (m + 1) := by omega
            have hst := hstep_to_next m
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hst
            rw [hinfCfg_eq n m rfl hne, hinfLbl_not_first n m rfl hf,
              hinfCfg_eq (n + 1) (m + 1) hb1 heq1]
            exact hst }
    -- Verify the three hypotheses of `hcof` for `⟨p, 0⟩` with `eO.symm (inp p)`.
    have hex_p_m : ∃ m, asched m = p := let ⟨m, _, hm⟩ := ha_p_inf 0; ⟨m, hm⟩
    let m₀ := Nat.find hex_p_m
    have hm₀_eq : asched m₀ = p := Nat.find_spec hex_p_m
    have hm₀_first : isFirst m₀ = true :=
      (isFirst_true_iff m₀).mpr fun j hj heq => Nat.find_min hex_p_m hj (heq.trans hm₀_eq)
    have hinv_p : RWImpl.InvokedIn α ⟨p, 0⟩ (eO.symm (inp p)) := by
      refine ⟨offset m₀, ?_, ?_⟩
      · have hb : blkOf (offset m₀) = m₀ :=
          hblkOf_unique (offset m₀) m₀ le_rfl (hoffset_strict m₀)
        change infLbl (offset m₀) = .invoke p (eO.symm (inp p))
        rw [hinfLbl_first_eq (offset m₀) m₀ hb hm₀_first rfl, hm₀_eq]
      · have hb : blkOf (offset m₀) = m₀ :=
          hblkOf_unique (offset m₀) m₀ le_rfl (hoffset_strict m₀)
        have hno : ¬ ∃ j < m₀, asched j = p := fun ⟨j, hj, hjeq⟩ =>
          Nat.find_min hex_p_m hj hjeq
        change ((infCfg (offset m₀)).proc p).opCount = 0
        rw [hinfCfg_eq (offset m₀) m₀ hb rfl]
        simp only [blockCfg, hno, ↓reduceIte]
    have hstep_pos : ∀ m, let n := if isFirst m then offset m + 1 else offset m
        α.labels n = .step (asched m) ∧ m ≤ n := by
      intro m
      dsimp only
      cases hf : isFirst m with
      | true =>
        have hstep_off : offset (m + 1) = offset m + 2 := by
          rw [hoffset_succ, hf]; rfl
        have hb : blkOf (offset m + 1) = m :=
          hblkOf_unique (offset m + 1) m (by omega) (by omega)
        have hne : offset m + 1 ≠ offset m := by omega
        refine ⟨?_, Nat.le_trans (hoffset_ge m) (Nat.le_succ _)⟩
        exact hinfLbl_first_ne (offset m + 1) m hb hf hne
      | false =>
        have hb : blkOf (offset m) = m :=
          hblkOf_unique (offset m) m le_rfl (hoffset_strict m)
        refine ⟨?_, hoffset_ge m⟩
        exact hinfLbl_not_first (offset m) m hb hf
    have hcorr_p : RWImpl.IsCorrect α p := by
      refine Or.inl fun N => ?_
      obtain ⟨m, hm, hmp⟩ := ha_p_inf N
      obtain ⟨hlbl, hle⟩ := hstep_pos m
      exact ⟨if isFirst m then offset m + 1 else offset m, le_trans hm hle, hmp ▸ hlbl⟩
    have hcscf_p : RWImpl.EventuallyConflictStepContentionFree obj α ⟨p, 0⟩ (eO.symm (inp p)) := by
      refine Or.inr ⟨offset K, fun n hn id' o' ⟨hlbl_n, hpend_n, _⟩ _ hconf => ?_⟩
      let m := blkOf n
      have hm_ge_K : K ≤ m := by
        by_contra hlt
        have hlt_n : n < offset (m + 1) := hblkOf_lt n
        by_cases heq : m + 1 = K
        · rw [heq] at hlt_n; omega
        · have := hoffset_mono (m + 1) K (by omega); omega
      have hact_ge_K : K ≤ actIdx m := le_trans hm_ge_K (hactIdx_ge m)
      have hinp_eq : inp (asched m) = inp p := hK (actIdx m) hact_ge_K (hactIdx_spec m)
      have hproc_and_cfg :
          id'.proc = asched m ∧ α.configs n = if isFirst m then invMidCfg m else blockCfg m := by
        cases hf : isFirst m with
        | true =>
          rcases eq_or_ne n (offset m) with heq | hne
          · have hinv := hinfLbl_first_eq n m rfl hf heq
            change infLbl n = .step id'.proc at hlbl_n
            rw [hinv] at hlbl_n
            nomatch hlbl_n
          · have hst := hinfLbl_first_ne n m rfl hf hne
            change infLbl n = .step id'.proc at hlbl_n
            rw [hst] at hlbl_n
            injection hlbl_n with hp_eq
            exact ⟨hp_eq.symm, by simp only [↓reduceIte]; exact hinfCfg_ne n m rfl hne⟩
        | false =>
          have hstep_off : offset (m + 1) = offset m + 1 := by rw [hoffset_succ, hf]; rfl
          have hge : offset m ≤ n := hblkOf_ge n
          have hlt : n < offset (m + 1) := hblkOf_lt n
          have heq : n = offset m := by omega
          have hst := hinfLbl_not_first n m rfl hf
          change infLbl n = .step id'.proc at hlbl_n
          rw [hst] at hlbl_n
          injection hlbl_n with hp_eq
          exact ⟨hp_eq.symm, by
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hinfCfg_eq n m rfl heq⟩
      obtain ⟨hproc_eq, hc_pre⟩ := hproc_and_cfg
      have ho'_eq : o' = eO.symm (inp (asched m)) := by
        rw [hc_pre, hproc_eq] at hpend_n
        have hq_act_m : (execAt π (π.initConfig inp) asched m).Active (asched m) := ha_act m
        have hq_dec_none :
            ((execAt π (π.initConfig inp) asched m).proc (asched m)).decided = none := hq_act_m
        cases hf : isFirst m with
        | true =>
          simp only [hf, ↓reduceIte, invMidCfg, Function.update_self] at hpend_n
          exact (Option.some.inj hpend_n).symm
        | false =>
          have hex_prev : ∃ j < m, asched j = asched m := (isFirst_false_iff m).mp hf
          simp only [hf, Bool.false_eq_true, ↓reduceIte, blockCfg, hex_prev, ↓reduceIte,
            hq_dec_none] at hpend_n
          exact (Option.some.inj hpend_n).symm
      obtain ⟨q, hq⟩ := hconf
      apply hq
      have hcomm_cons : CommutesAt consensusObj (eQ q) (inp p) (inp p) := by
        cases hq_val : eQ q with
        | none => exact (commutesAt_consensusObj_none_iff _ _).mpr rfl
        | some d => exact commutesAt_consensusObj_some d _ _
      rw [ho'_eq, hinp_eq]
      have hcomm_eq : ∀ a b, eO a = inp p → eO b = inp p → CommutesAt obj q a b := by
        intro a b ha hb
        rw [commutesAt_iff]
        refine ⟨eQ.injective ?_, eR.injective ?_, eR.injective ?_⟩
        · rw [(hstep b _).1, (hstep a q).1, (hstep a _).1, (hstep b q).1, ha, hb]
        · rw [(hstep a q).2, (hstep a _).2, (hstep b q).1, ha, hb]
          exact hcomm_cons.2.1
        · rw [(hstep b _).2, (hstep a q).1, (hstep b q).2, ha, hb]
          exact hcomm_cons.2.2
      exact hcomm_eq _ _ (eO.apply_symm_apply _) (eO.apply_symm_apply _)
    obtain ⟨n, ⟨⟨o', hlbl_n, _, _⟩, hpend_next⟩⟩ :=
      hcof α ⟨p, 0⟩ (eO.symm (inp p)) hinv_p hcorr_p hcscf_p
    let m := blkOf n
    have hnext_and_proc : α.configs (n + 1) = blockCfg (m + 1) ∧ asched m = p := by
      have hge : offset m ≤ n := hblkOf_ge n
      have hlt : n < offset (m + 1) := hblkOf_lt n
      cases hf : isFirst m with
      | true =>
        have hstep_off : offset (m + 1) = offset m + 2 := by rw [hoffset_succ, hf]; rfl
        rcases eq_or_ne n (offset m) with heq | hne
        · have hinv := hinfLbl_first_eq n m rfl hf heq
          change infLbl n = .step p at hlbl_n
          rw [hinv] at hlbl_n
          nomatch hlbl_n
        · have hneq1 : n = offset m + 1 := by omega
          have hb1 : blkOf (n + 1) = m + 1 :=
            hblkOf_unique (n + 1) (m + 1) (by omega)
              (Nat.lt_of_le_of_lt (by omega) (hoffset_strict (m + 1)))
          have heq1 : n + 1 = offset (m + 1) := by omega
          have hst := hinfLbl_first_ne n m rfl hf hne
          change infLbl n = .step p at hlbl_n
          rw [hst] at hlbl_n
          injection hlbl_n with hp_eq
          exact ⟨hinfCfg_eq (n + 1) (m + 1) hb1 heq1, hp_eq⟩
      | false =>
        have hstep_off : offset (m + 1) = offset m + 1 := by rw [hoffset_succ, hf]; rfl
        have hne : n = offset m := by omega
        have hb1 : blkOf (n + 1) = m + 1 :=
          hblkOf_unique (n + 1) (m + 1) (by omega)
            (Nat.lt_of_le_of_lt (by omega) (hoffset_strict (m + 1)))
        have heq1 : n + 1 = offset (m + 1) := by omega
        have hst := hinfLbl_not_first n m rfl hf
        change infLbl n = .step p at hlbl_n
        rw [hst] at hlbl_n
        injection hlbl_n with hp_eq
        exact ⟨hinfCfg_eq (n + 1) (m + 1) hb1 heq1, hp_eq⟩
    obtain ⟨hnext_eq, hproc_eq⟩ := hnext_and_proc
    rw [hnext_eq] at hpend_next
    have hex_p : ∃ j < m + 1, asched j = p := ⟨m, Nat.lt_succ_self m, hproc_eq⟩
    have hp_act_next : ((execAt π (π.initConfig inp) asched (m + 1)).proc p).decided = none :=
      ha_p_act (m + 1)
    simp only [blockCfg, hex_p, ↓reduceIte, hp_act_next] at hpend_next
    exact absurd hpend_next (by simp)

/-- Any linearizable, conflict-obstruction-free read-write implementation of `consensusObj`
induces a single-shot binary consensus `Protocol` satisfying `SolvesCOFConsensus`. -/
theorem RWImpl.solvesCOFConsensus_toConsensusProtocol
    (impl : RWImpl P Val initMem Bool Bool S)
    (hlin : impl.IsLinearizable consensusObj)
    (hcof : impl.IsConflictObstructionFree consensusObj) :
    SolvesCOFConsensus impl.toConsensusProtocol := by
  have h := solvesCOFConsensus_of_impl_equiv impl (Equiv.refl Bool) (Equiv.refl Bool)
    (Equiv.refl (Option Bool)) rfl (fun _ _ => ⟨rfl, rfl⟩) hlin hcof
  have heq : impl.toConsensusProtocolOfEquiv (Equiv.refl Bool) (Equiv.refl Bool) =
      impl.toConsensusProtocol := by
    simp only [RWImpl.toConsensusProtocolOfEquiv, RWImpl.toConsensusProtocol, Equiv.refl_symm,
      Equiv.refl_apply]
    congr 1
    funext p s r
    cases impl.ret p s r <;> rfl
  exact heq ▸ h

/-- **Theorem 6 (`th:no_quasi_cons`, `main.tex` L1097–1099) — implementation form**: No read-write
shared-memory algorithm over a process set containing three distinct processes `{p₀, p₁, p₂}` is
both linearizable and conflict-obstruction-free for `consensusObj`. -/
theorem no_cof_consensus_impl
    (impl : RWImpl P Val initMem Bool Bool S)
    {p₀ p₁ p₂ : P} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    ¬ (impl.IsLinearizable consensusObj ∧ impl.IsConflictObstructionFree consensusObj) := by
  rintro ⟨hlin, hcof⟩
  exact no_cof_consensus_protocol impl.toConsensusProtocol h01 h02 h12
    (impl.solvesCOFConsensus_toConsensusProtocol hlin hcof)

/-- **Theorem 6 (`th:no_quasi_cons`, `main.tex` L1097–1099) — finite implementation form**: No
read-write shared-memory algorithm over `[Fintype P]` with `3 ≤ Fintype.card P` is both
linearizable and conflict-obstruction-free for `consensusObj`. -/
theorem no_cof_consensus_impl_of_card [Fintype P]
    (impl : RWImpl P Val initMem Bool Bool S)
    (hcard : 3 ≤ Fintype.card P) :
    ¬ (impl.IsLinearizable consensusObj ∧ impl.IsConflictObstructionFree consensusObj) := by
  obtain ⟨p₀, p₁, p₂, h01, h02, h12⟩ := exists_three_distinct hcard
  exact no_cof_consensus_impl impl h01 h02 h12

end ImplBridgeAndCorollary

/-- **Corollary 7 (`cor:no_cof_univ`, `main.tex` L1123–1125)**: No universal construction algorithm
in the read-write shared-memory model over three or more distinct processes `{p₀, p₁, p₂}` is
conflict-obstruction-free. -/
theorem no_cof_universal_construction.{u, v, w} {P : Type v} [DecidableEq P]
    (U : RWUniversalConstruction.{u, v, w} P)
    {p₀ p₁ p₂ : P} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    ¬ U.IsConflictObstructionFree := by
  intro hcof
  let obj := uliftObj.{u} consensusObj
  let _ := U.decRegIdx obj
  have hlin := U.linearizable obj
  have hcof_obj := hcof obj
  have hprot := solvesCOFConsensus_of_impl_equiv (U.impl obj) Equiv.ulift Equiv.ulift Equiv.ulift
    rfl (fun _ _ => ⟨rfl, rfl⟩) hlin hcof_obj
  exact no_cof_consensus_protocol _ h01 h02 h12 hprot

/-- **Corollary 7 (`cor:no_cof_univ`, `main.tex` L1123–1125) — finite process set form**: No
universal construction algorithm in the read-write shared-memory model over `[Fintype P]` with
`3 ≤ Fintype.card P` is conflict-obstruction-free. -/
theorem no_cof_universal_construction_of_card.{u, v, w} {P : Type v} [Fintype P] [DecidableEq P]
    (U : RWUniversalConstruction.{u, v, w} P)
    (hcard : 3 ≤ Fintype.card P) :
    ¬ U.IsConflictObstructionFree := by
  obtain ⟨p₀, p₁, p₂, h01, h02, h12⟩ := exists_three_distinct hcard
  exact no_cof_universal_construction U h01 h02 h12

end Papers.arxiv_2602_04013

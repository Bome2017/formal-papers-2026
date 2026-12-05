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

public import Papers.arxiv_2602_04013.Defs
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Conflict-Obstruction-Freedom vs. Obstruction-Freedom and Wait-Freedom (Section 3)

Formalization of the two characterization lemmas of Section 3 of *"Pending Conflicts Make
Progress Impossible"* (`arXiv:2602.04013`, `main.tex` lines 521–562), together with the general
hierarchy `Wait-Free → Conflict-Obstruction-Free → Obstruction-Free` and concrete non-vacuity
witnesses.

## Main results

* `Papers.arxiv_2602_04013.RWImpl.IsWaitFree.isConflictObstructionFree`,
  `Papers.arxiv_2602_04013.RWImpl.IsConflictObstructionFree.isObstructionFree`:
  for every sequential object, wait-freedom implies conflict-obstruction-freedom, which implies
  obstruction-freedom.
* `Papers.arxiv_2602_04013.RWImpl.isConflictObstructionFree_iff_isObstructionFree` (Lemma 1,
  `main.tex` L521–525): if `∀ o o', Conflicts obj o o'`, then an implementation is
  conflict-obstruction-free iff it is obstruction-free.
* `Papers.arxiv_2602_04013.RWImpl.isConflictObstructionFree_iff_isWaitFree` (Lemma 2,
  `main.tex` L539–543): if `∀ o o', ¬ Conflicts obj o o'`, then an implementation is
  conflict-obstruction-free iff it is wait-free.
* `Papers.arxiv_2602_04013.incOnlyCounterObj`, `Papers.arxiv_2602_04013.incOnlyCounterImpl`,
  `Papers.arxiv_2602_04013.oneProcImpl`: concrete linearizable, wait-free, COF, and OF
  witnesses inhabiting both extremes (`≍ = O × O` and `≍ = ∅`) as well as mixed conflict
  relations.
-/

public section

namespace Papers.arxiv_2602_04013

open Cslib.Distributed.SharedMemory
open Cslib.Distributed.ConcurrentObjects

namespace RWImpl

section HierarchyAndEquivalences

variable {P I O R Q S : Type*} {Val : I → Type*} {initMem : ∀ i, Val i}
  [DecidableEq P] [DecidableEq I]

/-- Eventual step-contention-freedom always implies eventual conflict-step-contention-freedom. -/
theorem eventuallyConflictStepContentionFree_of_stepContentionFree
    {obj : ObjSpec O R Q} {impl : RWImpl P Val initMem O R S}
    {α : impl.InfiniteExec} {id : OpId P} {o : O}
    (h : EventuallyStepContentionFree α id) :
    EventuallyConflictStepContentionFree obj α id o := by
  rcases h with hcomp | ⟨N, hN⟩
  · exact Or.inl hcomp
  · refine Or.inr ⟨N, fun n hn id' o' hstep hne _ => ?_⟩
    exact hne (hN n hn id' ⟨o', hstep⟩)

/-- Every wait-free implementation is conflict-obstruction-free (`main.tex`, Section 3). -/
theorem IsWaitFree.isConflictObstructionFree {obj : ObjSpec O R Q}
    {impl : RWImpl P Val initMem O R S} (hwf : impl.IsWaitFree) :
    impl.IsConflictObstructionFree obj :=
  fun α id o hinv hcorr _ => hwf α id o hinv hcorr

/-- Every conflict-obstruction-free implementation is obstruction-free
(`main.tex`, Section 3). -/
theorem IsConflictObstructionFree.isObstructionFree {obj : ObjSpec O R Q}
    {impl : RWImpl P Val initMem O R S} (hcof : impl.IsConflictObstructionFree obj) :
    impl.IsObstructionFree :=
  fun α id o hinv hcorr hscf =>
    hcof α id o hinv hcorr (eventuallyConflictStepContentionFree_of_stepContentionFree hscf)

/-- When every pair of operations conflicts (`≍ = O × O`), eventual conflict-step-contention
freedom coincides with eventual step-contention freedom (`main.tex`, Section 3, proof of
Lemma 1). -/
theorem eventuallyConflictStepContentionFree_iff_stepContentionFree
    {obj : ObjSpec O R Q} {impl : RWImpl P Val initMem O R S}
    (hall : ∀ o o' : O, Conflicts obj o o')
    (α : impl.InfiniteExec) (id : OpId P) (o : O) :
    EventuallyConflictStepContentionFree obj α id o ↔ EventuallyStepContentionFree α id := by
  constructor
  · intro h
    rcases h with hcomp | ⟨N, hN⟩
    · exact Or.inl hcomp
    · refine Or.inr ⟨N, fun n hn id' ⟨o', hstep⟩ => ?_⟩
      by_contra hne
      exact hN n hn id' o' hstep hne (hall o o')
  · exact eventuallyConflictStepContentionFree_of_stepContentionFree

/-- **Lemma 1** (`main.tex`, Section 3, L521–525): if the induced conflict relation of `obj` is
universal (`∀ o o', Conflicts obj o o'`), then a read-write implementation `impl` is
conflict-obstruction-free if and only if it is obstruction-free. -/
theorem isConflictObstructionFree_iff_isObstructionFree
    (obj : ObjSpec O R Q) (impl : RWImpl P Val initMem O R S)
    (hall : ∀ o o' : O, Conflicts obj o o') :
    impl.IsConflictObstructionFree obj ↔ impl.IsObstructionFree := by
  constructor
  · exact IsConflictObstructionFree.isObstructionFree
  · intro hof α id o hinv hcorr hcscf
    exact hof α id o hinv hcorr
      ((eventuallyConflictStepContentionFree_iff_stepContentionFree hall α id o).mp hcscf)

/-- When no two operations conflict (`≍ = ∅`), every operation instance in every infinite
execution is eventually conflict-step-contention free (`main.tex`, Section 3, proof of
Lemma 2). -/
theorem eventuallyConflictStepContentionFree_of_no_conflicts
    {obj : ObjSpec O R Q} {impl : RWImpl P Val initMem O R S}
    (hempty : ∀ o o' : O, ¬ Conflicts obj o o')
    (α : impl.InfiniteExec) (id : OpId P) (o : O) :
    EventuallyConflictStepContentionFree obj α id o :=
  Or.inr ⟨0, fun _ _ _ o' _ _ => hempty o o'⟩

/-- **Lemma 2** (`main.tex`, Section 3, L539–543): if the induced conflict relation of `obj` is
empty (`∀ o o', ¬ Conflicts obj o o'`), then a read-write implementation `impl` is
conflict-obstruction-free if and only if it is wait-free. -/
theorem isConflictObstructionFree_iff_isWaitFree
    (obj : ObjSpec O R Q) (impl : RWImpl P Val initMem O R S)
    (hempty : ∀ o o' : O, ¬ Conflicts obj o o') :
    impl.IsConflictObstructionFree obj ↔ impl.IsWaitFree := by
  constructor
  · intro hcof α id o hinv hcorr
    exact hcof α id o hinv hcorr
      (eventuallyConflictStepContentionFree_of_no_conflicts hempty α id o)
  · exact IsWaitFree.isConflictObstructionFree

end HierarchyAndEquivalences

end RWImpl

/-! ### Concrete non-vacuity witnesses for Lemmas 1 and 2 -/

/-- Increment-only counter sequential object `(ℕ, 0, Unit, Unit, ((), n) ↦ (n + 1, ()))`: all
operations commute (`≍ = ∅`). -/
@[expose]
def incOnlyCounterObj : ObjSpec Unit Unit ℕ where
  init := 0
  step _ n := (n + 1, ())

/-- No two operations on `incOnlyCounterObj` conflict (`≍ = ∅`). -/
theorem not_conflicts_incOnlyCounterObj (o o' : Unit) :
    ¬ Conflicts incOnlyCounterObj o o' := by
  rintro ⟨q, hq⟩
  exact hq ⟨rfl, rfl, rfl⟩

/-- Single-step read-write implementation of `incOnlyCounterObj` for arbitrary process type `P`:
each invocation performs one dummy read of a single `Unit` register and immediately returns `()`. -/
@[expose]
def incOnlyCounterImpl (P : Type*) :
    RWImpl P (fun _ : Unit => Unit) (fun _ => ()) Unit Unit Unit where
  initLocal _ := ()
  onInvoke _ _ _ := ()
  target _ _ := ()
  regOp _ _ := .read
  next _ _ _ := ()
  ret _ _ _ := some ()

private theorem isWaitFree_of_oneStep {P I O R S : Type*} {Val : I → Type*}
    {initMem : ∀ i, Val i} [DecidableEq P] [DecidableEq I]
    {impl : RWImpl P Val initMem O R S}
    (hstep_completes : ∀ p s r, (impl.ret p s r).isSome = true) :
    impl.IsWaitFree := by
  intro β id o ⟨n₀, hlbl₀, hcnt₀⟩ hcorr
  by_contra hnotcomp
  have hpend : RWImpl.PendingIn β id := ⟨⟨o, n₀, hlbl₀, hcnt₀⟩, hnotcomp⟩
  have hinf : ∀ N, ∃ n ≥ N, RWImpl.ProcTakesStepAt β n id.proc :=
    hcorr.resolve_right fun hno => hno ⟨id.idx, hpend⟩
  have htr₀ := β.valid n₀
  rw [hlbl₀] at htr₀
  have hst : ∀ m ≥ n₀ + 1,
      ((β.configs m).proc id.proc).pending = some o ∧
        ((β.configs m).proc id.proc).opCount = id.idx := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [htr₀.2]
      simp only [Function.update_self, hcnt₀, and_self]
    | succ k hk ih =>
      have htrk := β.valid k
      cases hlk : β.labels k with
      | invoke q o' =>
        rw [hlk] at htrk
        rcases eq_or_ne q id.proc with rfl | hne
        · exact absurd (ih.1.symm.trans htrk.1) (by simp)
        · rw [htrk.2]
          simpa only [Function.update_of_ne hne.symm] using ih
      | step q =>
        rw [hlk] at htrk
        rcases eq_or_ne q id.proc with rfl | hne
        · exfalso
          have htakes : RWImpl.TakesOpStepAt β k id o := ⟨hlk, ih.1, ih.2⟩
          have hcomp : RWImpl.CompletesAt β k id := by
            refine ⟨⟨o, htakes⟩, ?_⟩
            rw [htrk.2, impl.applyStep_of_pending_some id.proc ih.1]
            simp only [Function.update_self]
            cases hr : impl.ret id.proc ((β.configs k).proc id.proc).localState
                ((registerObj (initMem _)).step (impl.regOp _ _)
                  ((β.configs k).mem _)).2 with
            | none =>
              have hsome := hstep_completes id.proc ((β.configs k).proc id.proc).localState
                ((registerObj (initMem _)).step (impl.regOp _ _) ((β.configs k).mem _)).2
              rw [hr] at hsome
              exact Bool.noConfusion hsome
            | some r => rfl
          exact hnotcomp ⟨k, hcomp⟩
        · rw [htrk.2, impl.applyStep_fst_proc_of_ne hne.symm]
          exact ih
  obtain ⟨n, hn, hproc⟩ := hinf (n₀ + 1)
  have hst_n := hst n hn
  have htrn := β.valid n
  rw [hproc] at htrn
  have hcomp : RWImpl.CompletesAt β n id := by
    refine ⟨⟨o, hproc, hst_n.1, hst_n.2⟩, ?_⟩
    rw [htrn.2, impl.applyStep_of_pending_some id.proc hst_n.1]
    simp only [Function.update_self]
    cases hr : impl.ret id.proc ((β.configs n).proc id.proc).localState
        ((registerObj (initMem _)).step (impl.regOp _ _) ((β.configs n).mem _)).2 with
    | none =>
      have hsome := hstep_completes id.proc ((β.configs n).proc id.proc).localState
        ((registerObj (initMem _)).step (impl.regOp _ _) ((β.configs n).mem _)).2
      rw [hr] at hsome
      exact Bool.noConfusion hsome
    | some r => rfl
  exact hnotcomp ⟨n, hcomp⟩

/-- `incOnlyCounterImpl P` is wait-free for every process type `P`. -/
theorem incOnlyCounterImpl_isWaitFree (P : Type*) [DecidableEq P] :
    (incOnlyCounterImpl P).IsWaitFree :=
  isWaitFree_of_oneStep (fun _ _ _ => rfl)

/-- `incOnlyCounterImpl P` is conflict-obstruction-free with respect to `incOnlyCounterObj`
for every process type `P` (joint non-vacuity witness for Lemma 2). -/
theorem incOnlyCounterImpl_isConflictObstructionFree (P : Type*) [DecidableEq P] :
    (incOnlyCounterImpl P).IsConflictObstructionFree incOnlyCounterObj :=
  (RWImpl.isConflictObstructionFree_iff_isWaitFree incOnlyCounterObj (incOnlyCounterImpl P)
    not_conflicts_incOnlyCounterObj).mpr (incOnlyCounterImpl_isWaitFree P)

/-- Single-process read-write implementation of any sequential object `obj : ObjSpec O R Q`
over `Unit` (stores the sequential object state locally and executes one dummy register read per
operation). -/
@[expose]
def oneProcImpl {O R Q : Type*} (obj : ObjSpec O R Q) :
    RWImpl Unit (fun _ : Unit => Unit) (fun _ => ()) O R (Q × Option O) where
  initLocal _ := (obj.init, none)
  onInvoke _ s o := (s.1, some o)
  target _ _ := ()
  regOp _ _ := .read
  next _ s _ :=
    match s.2 with
    | none => (s.1, none)
    | some o => ((obj.step o s.1).1, none)
  ret _ s _ :=
    match s.2 with
    | none => none
    | some o => some (obj.step o s.1).2

/-- `oneProcImpl obj` is wait-free (hence conflict-obstruction-free and obstruction-free) for
every sequential object `obj`. In particular, instantiating `obj := testAndSetObj` provides a
joint non-vacuity witness for Lemma 1 (`∀ o o', Conflicts testAndSetObj o o'`). -/
theorem oneProcImpl_isWaitFree {O R Q : Type*} (obj : ObjSpec O R Q) :
    (oneProcImpl obj).IsWaitFree := by
  intro α id o ⟨n₀, hlbl₀, hcnt₀⟩ hcorr
  by_contra hnotcomp
  have hpend : RWImpl.PendingIn α id := ⟨⟨o, n₀, hlbl₀, hcnt₀⟩, hnotcomp⟩
  have hinf : ∀ N, ∃ n ≥ N, RWImpl.ProcTakesStepAt α n id.proc :=
    hcorr.resolve_right fun hno => hno ⟨id.idx, hpend⟩
  have htr₀ := α.valid n₀
  rw [hlbl₀] at htr₀
  have hst : ∀ m ≥ n₀ + 1,
      ((α.configs m).proc ()).pending = some o ∧
        ((α.configs m).proc ()).localState.2 = some o ∧
        ((α.configs m).proc ()).opCount = id.idx := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [htr₀.2]
      cases id.proc
      simp only [Function.update_self, oneProcImpl, hcnt₀, and_self]
    | succ k hk ih =>
      have htrk := α.valid k
      cases hlk : α.labels k with
      | invoke q o' =>
        cases q
        rw [hlk] at htrk
        exact absurd (ih.1.symm.trans htrk.1) (by simp)
      | step q =>
        cases q
        cases hproc_eq : id.proc
        rw [hlk] at htrk
        exfalso
        have hcomp : RWImpl.CompletesAt α k id := by
          refine ⟨⟨o, ?_, ?_, ?_⟩, ?_⟩
          · rw [hproc_eq]; exact hlk
          · rw [hproc_eq]; exact ih.1
          · rw [hproc_eq]; exact ih.2.2
          · rw [hproc_eq, htrk.2, (oneProcImpl obj).applyStep_of_pending_some () ih.1]
            simp only [oneProcImpl, ih.2.1, Function.update_self]
        exact hnotcomp ⟨k, hcomp⟩
  obtain ⟨n, hn, hproc⟩ := hinf (n₀ + 1)
  have hst_n := hst n hn
  have htrn := α.valid n
  rw [hproc] at htrn
  cases hpeq : id.proc
  have hcomp : RWImpl.CompletesAt α n id := by
    refine ⟨⟨o, hproc, ?_, ?_⟩, ?_⟩
    · rw [hpeq]; exact hst_n.1
    · rw [hpeq]; exact hst_n.2.2
    · rw [hpeq, htrn.2]
      rw [hpeq] at htrn
      rw [(oneProcImpl obj).applyStep_of_pending_some () hst_n.1]
      simp only [oneProcImpl, hst_n.2.1, Function.update_self]
  exact hnotcomp ⟨n, hcomp⟩

private theorem evalMachine_append_inv_resp {P O R Q : Type*} (obj : ObjSpec O R Q)
    (cs : List (OpCall P (fun _ : Unit => O) (fun _ : Unit => R))) (p : P) (o : O) :
    ∀ (st : Q),
      SeqSpec.evalMachine () (fun q op => obj.step op q) st (cs.flatMap OpCall.toEvents) →
      SeqSpec.evalMachine () (fun q op => obj.step op q) st
        ((cs ++ [(⟨p, (), o,
          (obj.step o (cs.foldl (fun q (c : OpCall P (fun _ : Unit => O) (fun _ : Unit => R)) =>
            (obj.step c.op q).1) st)).2⟩ :
          OpCall P (fun _ : Unit => O) (fun _ : Unit => R))]).flatMap OpCall.toEvents) := by
  induction cs with
  | nil =>
    intro st _
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, OpCall.toEvents,
      List.append_nil]
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  | cons c rest ih =>
    intro st hev
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append] at hev ⊢
    obtain ⟨_, _, hp, hres, hrest⟩ := hev
    exact ⟨rfl, rfl, hp, hres, ih (obj.step c.op st).1 hrest⟩

/-- Every single-process sequential execution of `oneProcImpl obj` is linearizable with respect to
`obj` (`main.tex`, Section 2). -/
theorem oneProcImpl_isLinearizable {O R Q : Type*} (obj : ObjSpec O R Q) :
    (oneProcImpl obj).IsLinearizable obj := by
  intro α
  let histAt (k : ℕ) (hk : k ≤ α.len) :
      History Unit (fun _ : Unit => O) (fun _ : Unit => R) :=
    ((List.finRange α.len).take k).flatMap fun j =>
      (oneProcImpl obj).labelEvents (α.configs j.castSucc) (α.labels j)
  have hinv : ∀ k (hk : k ≤ α.len),
      let st := (α.configs ⟨k, Nat.lt_succ_of_le hk⟩).proc ()
      ∃ cs : List (OpCall Unit (fun _ : Unit => O) (fun _ : Unit => R)),
        SeqSpec.evalMachine () (fun q op => obj.step op q) obj.init (cs.flatMap OpCall.toEvents) ∧
        st.localState.1 = cs.foldl (fun q c => (obj.step c.op q).1) obj.init ∧
        st.localState.2 = st.pending ∧
        match st.pending with
        | none => histAt k hk = cs.flatMap OpCall.toEvents
        | some o => histAt k hk = cs.flatMap OpCall.toEvents ++ [.inv () () o] := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨[], trivial, ?_, ?_, ?_⟩
      · simp only [α.init_eq, RWImpl.initConfig_proc, oneProcImpl, List.foldl_nil]
      · simp only [α.init_eq, RWImpl.initConfig_proc, oneProcImpl]
      · simp only [α.init_eq, RWImpl.initConfig_proc, histAt, List.take_zero, List.flatMap_nil]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ α.len := Nat.le_of_succ_le hk
      have hk_lt : k < α.len := Nat.lt_of_succ_le hk
      obtain ⟨cs, hev, hq, hloc, hhist⟩ := ih hk_le
      have htake : (List.finRange α.len).take (k + 1) =
          (List.finRange α.len).take k ++ [(⟨k, hk_lt⟩ : Fin α.len)] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hk_lt)]
        simp only [List.getElem_finRange, Fin.cast_mk]
      have hhist_succ : histAt (k + 1) hk =
          histAt k hk_le ++
            (oneProcImpl obj).labelEvents (α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩)
              (α.labels ⟨k, hk_lt⟩) := by
        simp only [histAt, htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Fin.castSucc_mk]
      have htr := α.valid ⟨k, hk_lt⟩
      cases hlbl : α.labels ⟨k, hk_lt⟩ with
      | invoke p o =>
        cases p
        rw [hlbl] at htr
        have hpend_none : ((α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).proc ()).pending = none :=
          htr.1
        rw [hpend_none] at hhist
        have hcfg_next : α.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
            { mem := (α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).mem
              proc := Function.update (α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).proc ()
                { localState := (oneProcImpl obj).onInvoke ()
                    ((α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).proc ()).localState o
                  pending := some o
                  opCount := ((α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).proc ()).opCount } } :=
          htr.2
        refine ⟨cs, hev, ?_, ?_, ?_⟩
        · simpa only [hcfg_next, Function.update_self, oneProcImpl] using hq
        · simp only [hcfg_next, Function.update_self, oneProcImpl]
        · simp only [hcfg_next, Function.update_self, hhist_succ, hlbl, RWImpl.labelEvents_invoke,
            hhist]
      | step p =>
        cases p
        rw [hlbl] at htr
        cases hpend : ((α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).proc ()).pending with
        | none =>
          have his : ((α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).proc ()).pending.isSome = true :=
            htr.1
          rw [hpend] at his
          exact Bool.noConfusion his
        | some o =>
          rw [hpend] at hhist hloc
          let st₀ := cs.foldl (fun q c => (obj.step c.op q).1) obj.init
          let cs' := cs ++ [⟨(), (), o, (obj.step o st₀).2⟩]
          have hloc_o : ((α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).proc ()).localState.2 = some o :=
            hloc
          have hq_eq : ((α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩).proc ()).localState.1 = st₀ := hq
          have hev' : SeqSpec.evalMachine () (fun q op => obj.step op q) obj.init
              (cs'.flatMap OpCall.toEvents) :=
            evalMachine_append_inv_resp obj cs () o obj.init hev
          have happly :=
            (oneProcImpl obj).applyStep_of_pending_some () hpend
          have hcfg_next : α.configs ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
              ((oneProcImpl obj).applyStep () (α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩)).1 :=
            htr.2
          have hsnd :
              ((oneProcImpl obj).applyStep () (α.configs ⟨k, Nat.lt_succ_of_le hk_le⟩)).2 =
                some (obj.step o st₀).2 := by
            rw [happly]
            simp only [oneProcImpl, hloc_o, hq_eq]
          refine ⟨cs', hev', ?_, ?_, ?_⟩
          · rw [hcfg_next, happly]
            simp only [oneProcImpl, hloc_o, hq_eq, Function.update_self, cs',
              List.foldl_append, List.foldl_cons, List.foldl_nil, st₀]
          · rw [hcfg_next, happly]
            simp only [oneProcImpl, hloc_o, Function.update_self]
          · rw [hcfg_next, happly, hhist_succ, hlbl,
              (oneProcImpl obj).labelEvents_step_some _ () hsnd]
            simp only [oneProcImpl, hloc_o, Function.update_self, hhist, cs',
              List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              OpCall.toEvents, List.append_assoc, List.cons_append, List.nil_append, st₀]
  obtain ⟨cs, hev, _, _, hhist⟩ := hinv α.len le_rfl
  have hfull : histAt α.len le_rfl = α.history := α.take_history_eq
  rw [hfull] at hhist
  have hproc_unit : ∀ (H : History Unit (fun _ : Unit => O) (fun _ : Unit => R)) (p : Unit),
      History.procSubhistory H p = H := fun H p => by
    cases p
    simp only [History.procSubhistory]
    exact List.filter_eq_self.mpr fun e _ => by
      cases e.proc
      rfl
  have hobj_unit : ∀ (H : History Unit (fun _ : Unit => O) (fun _ : Unit => R)),
      History.objSubhistory H () = H := fun H =>
    History.objSubhistory_eq_self_of_forall_obj fun e _ => Subsingleton.elim e.obj ()
  let S := cs.flatMap OpCall.toEvents
  have hseqS : History.IsSequential S := History.isSequential_flatMap_toEvents cs
  have hlegS : History.IsLegal (toSeqSpec Unit obj) S := fun x => by
    cases x
    rw [hobj_unit S]
    exact (SeqSpec.mem_ofMachine_allowed () obj.init (fun q o => obj.step o q) S).mpr hev
  cases hpend : ((α.configs ⟨α.len, Nat.lt_succ_self α.len⟩).proc ()).pending with
  | none =>
    rw [hpend] at hhist
    have hwf : History.WellFormed α.history := fun p => by
      rw [hproc_unit, hhist]; exact hseqS
    have hcomp_eq : History.complete α.history = S := by
      rw [hhist]
      exact History.complete_eq_self_of_isSequential_even hseqS
        (by rw [History.length_flatMap_toEvents]; omega)
    refine ⟨α.history, History.IsExtension.refl hwf, S, hseqS, hlegS,
      fun p => by rw [hcomp_eq], fun e₀ e₁ _ _ hprec => ?_⟩
    rwa [hhist] at hprec
  | some o =>
    rw [hpend] at hhist
    have hwf : History.WellFormed α.history := fun p => by
      rw [hproc_unit, hhist]; exact History.isSequential_flatMap_toEvents_append_inv cs () () o
    have hcomp_eq : History.complete α.history = S := by
      rw [hhist]; exact History.complete_flatMap_append_inv cs () () o
    refine ⟨α.history, History.IsExtension.refl hwf, S, hseqS, hlegS,
      fun p => by rw [hcomp_eq], fun e₀ e₁ hc₀ hc₁ hprec => ?_⟩
    obtain ⟨r₀, i₁, hr₀, hi₁, hlt⟩ := hprec
    have hlt₀ : 2 * e₀.idx + 1 < (History.procSubhistory S e₀.proc).length := by
      have h := (History.isCompletedOp_iff_lt_length α.history e₀).mp hc₀
      rw [hproc_unit, hhist, List.length_append, History.length_flatMap_toEvents,
        List.length_singleton] at h
      rw [hproc_unit, History.length_flatMap_toEvents]
      omega
    have hlt₁ : 2 * e₁.idx < (History.procSubhistory S e₁.proc).length := by
      have h := (History.isCompletedOp_iff_lt_length α.history e₁).mp hc₁
      rw [hproc_unit, hhist, List.length_append, History.length_flatMap_toEvents,
        List.length_singleton] at h
      rw [hproc_unit, History.length_flatMap_toEvents]
      omega
    have hr₀' : History.respPos S e₀ = some r₀ := by
      rw [History.respPos, hhist] at hr₀
      exact (History.nthProcPos_append_left [.inv () () o] hlt₀).symm.trans hr₀
    have hi₁' : History.invPos S e₁ = some i₁ := by
      rw [History.invPos, hhist] at hi₁
      exact (History.nthProcPos_append_left [.inv () () o] hlt₁).symm.trans hi₁
    exact ⟨r₀, i₁, hr₀', hi₁', hlt⟩

/-- `oneProcImpl testAndSetObj` is linearizable, conflict-obstruction-free, and obstruction-free,
with universal conflict relation `∀ o o', Conflicts testAndSetObj o o'` (joint non-vacuity witness
for Lemma 1). -/
theorem oneProcImpl_testAndSet_witness :
    (∀ o o' : Unit, Conflicts testAndSetObj o o') ∧
      (oneProcImpl testAndSetObj).IsLinearizable testAndSetObj ∧
      (oneProcImpl testAndSetObj).IsConflictObstructionFree testAndSetObj ∧
      (oneProcImpl testAndSetObj).IsObstructionFree := by
  have hwf := oneProcImpl_isWaitFree testAndSetObj
  have hcof := hwf.isConflictObstructionFree (obj := testAndSetObj)
  exact ⟨conflicts_testAndSetObj, oneProcImpl_isLinearizable testAndSetObj, hcof,
    (RWImpl.isConflictObstructionFree_iff_isObstructionFree testAndSetObj
      (oneProcImpl testAndSetObj) conflicts_testAndSetObj).mp hcof⟩

/-- `oneProcImpl incOnlyCounterObj` is linearizable, conflict-obstruction-free, and wait-free,
with empty conflict relation `∀ o o', ¬ Conflicts incOnlyCounterObj o o'` (joint non-vacuity
witness for Lemma 2). -/
theorem oneProcImpl_incOnlyCounter_witness :
    (∀ o o' : Unit, ¬ Conflicts incOnlyCounterObj o o') ∧
      (oneProcImpl incOnlyCounterObj).IsLinearizable incOnlyCounterObj ∧
      (oneProcImpl incOnlyCounterObj).IsConflictObstructionFree incOnlyCounterObj ∧
      (oneProcImpl incOnlyCounterObj).IsWaitFree := by
  have hwf := oneProcImpl_isWaitFree incOnlyCounterObj
  have hcof := (RWImpl.isConflictObstructionFree_iff_isWaitFree incOnlyCounterObj
    (oneProcImpl incOnlyCounterObj) not_conflicts_incOnlyCounterObj).mpr hwf
  exact ⟨not_conflicts_incOnlyCounterObj, oneProcImpl_isLinearizable incOnlyCounterObj, hcof, hwf⟩

end Papers.arxiv_2602_04013

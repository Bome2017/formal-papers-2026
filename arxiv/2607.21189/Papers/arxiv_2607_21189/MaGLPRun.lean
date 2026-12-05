module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21189.MaGLPLiftedAgent

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Basic

/-!
# Proper maGLP Runs, Outcomes, and Live-Reader Invariants (Definition 3.7)

This module defines finite maGLP runs over an agent group `P` and GLP program `M`, per-agent
properness and per-agent outcomes (Definition 3.7, `def:maglp-proper-run`), the initial SO
hypothesis (`MaGLPInitSO`), and the lifted initial goal `liftedInitGoal` together with the
live-reader and list-permutation lemmas used by `MaGLPDeduction.lean`:

- `WriterSubst.mem_head_vars_of_unifier_rhs`: for variable-apart atoms `a` and `h` and any
  writer unifier `σ`, every variable in the RHS of a writer from `a` lies in `h.vars`.
- `ReaderReach` & `ReaderLive`: readers reachable from active goals through a `ReaderSubst`, with
  backwards preservation across `AsyncCGLP` `Reduce` and `Communicate` steps.
- `MaGLPRunStep`, `MaGLPRun`, `MaGLPInitSO`, `maGLPInitConfig`, `maGLPInitConfig_so`,
  `MaGLPRun.agentUsedVars`, `MaGLPRun.IsProper`, `MaGLPRun.Outcome`, `liftedInitGoal`, and
  `liftedInitGoal_so`.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

section UnifierAndLiveHelpers

variable {L : Language.{u, v}} {V : Type w} {Id : Type z}

/-- For variable-apart atoms `a` and `h` and any writer unifier `σ`, every variable occurring in
the RHS `t` of a binding `(x, t) ∈ σ.bindings` for a writer `x` in `a` lies in `h.vars`. -/
theorem WriterSubst.mem_head_vars_of_unifier_rhs [DecidableEq V]
    {a h : Atom L (GLPVar V)} {σ : WriterSubst L V}
    (hunif : a.subst σ.toFun = h.subst σ.toFun)
    (hapart : VarsApart a.vars h.vars)
    {x : V} {t : L.Term (GLPVar V)} (hxt : (x, t) ∈ σ.bindings)
    (hxA : GLPVar.writer x ∈ a.vars)
    {v : GLPVar V} (hv : v ∈ termVars t) :
    v ∈ h.vars := by
  by_contra hvH
  have hv_aσ : v ∈ (a.subst σ.toFun).vars := by
    rw [Atom.vars_subst, List.mem_flatMap]
    refine ⟨.writer x, hxA, ?_⟩
    rwa [WriterSubst.toFun_writer_of_mem hxt]
  rw [hunif, Atom.vars_subst, List.mem_flatMap] at hv_aσ
  rcases hv_aσ with ⟨w, hwH, hvw⟩
  cases w with
  | reader r =>
    simp only [WriterSubst.toFun_reader, termVars_var, List.mem_singleton] at hvw
    subst hvw; exact hvH hwH
  | writer y =>
    cases hl : σ.lookup y with
    | none =>
      rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff y).mp hl),
        termVars_var, List.mem_singleton] at hvw
      subst hvw; exact hvH hwH
    | some s =>
      have hys := (σ.lookup_eq_some_iff y s).mp hl
      rw [WriterSubst.toFun_writer_of_mem hys] at hvw
      have hxy : x ≠ y := (varsApart_iff a.vars h.vars).mp hapart (.writer x) hxA (.writer y) hwH
      obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hxt
      have hys_rest : (y, s) ∈ l₁ ++ l₂ := by
        rw [hsplit, List.mem_append, List.mem_cons] at hys
        rcases hys with h1 | h2 | h3
        · exact List.mem_append_left _ h1
        · exact False.elim (hxy (Prod.mk.inj h2).1.symm)
        · exact List.mem_append_right _ h3
      have hnd := σ.joint_so
      rw [hsplit, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
      have hnd2 := List.nodup_append.mp hnd.2.1
      rcases List.mem_append.mp hys_rest with h1 | h2
      · exact hnd.2.2 v (List.mem_flatMap.mpr ⟨(y, s), h1, List.mem_cons_of_mem _ hvw⟩)
          v (List.mem_append_left _ (List.mem_cons_of_mem _ hv)) rfl
      · exact hnd2.2.2 v (List.mem_cons_of_mem _ hv)
          v (List.mem_flatMap.mpr ⟨(y, s), h2, List.mem_cons_of_mem _ hvw⟩) rfl

/-- Directed reader-dependency reachability in a `ReaderSubst`: `ReaderReach σ x y` holds when
`y?` is reachable from `x?` by following zero or more bindings `{u? := t} ∈ σ`. -/
inductive ReaderReach (σ : ReaderSubst L V) : V → V → Prop
  | refl (x : V) : ReaderReach σ x x
  | step {x y z : V} {u : L.Term (GLPVar V)}
      (hmem : σ.map x = some u)
      (hy : GLPVar.reader y ∈ termVars u)
      (hrest : ReaderReach σ y z) : ReaderReach σ x z

theorem ReaderReach.trans {σ : ReaderSubst L V} {x y z : V}
    (h₁ : ReaderReach σ x y) (h₂ : ReaderReach σ y z) : ReaderReach σ x z := by
  induction h₁ with
  | refl _ => exact h₂
  | step hmem hy _ ih => exact .step hmem hy (ih h₂)

theorem ReaderReach.mono {σ σ' : ReaderSubst L V} (hsub : σ.SubMap σ') {x y : V}
    (h : ReaderReach σ x y) : ReaderReach σ' x y := by
  induction h with
  | refl x => exact .refl x
  | step hmem hy _ ih => exact .step (hsub _ _ hmem) hy ih

theorem ReaderReach.of_resolvesTo [DecidableEq V] {σ : ReaderSubst L V}
    {s T : L.Term (GLPVar V)} (h : ResolvesTo σ s T)
    {y : V} (hy : GLPVar.reader y ∈ termVars T) :
    ∃ x : V, GLPVar.reader x ∈ termVars s ∧ ReaderReach σ x y := by
  induction h with
  | refl _ => exact ⟨y, hy, .refl y⟩
  | @step s₁ s₂ s₃ x u hmem _ hocc hsub _ ih =>
    obtain ⟨w, hw, hreach⟩ := ih hy
    rw [hsub, termVars_subst, List.mem_flatMap] at hw
    rcases hw with ⟨v, hv, hwv⟩
    cases v with
    | writer _ => simp [ReaderSubst.toFun_writer, termVars_var] at hwv
    | reader z =>
      by_cases hzx : z = x
      · subst hzx
        rw [ReaderSubst.toFun_single_reader_self] at hwv
        exact ⟨z, hv, .step hmem hwv hreach⟩
      · rw [ReaderSubst.toFun_single_reader_of_ne hzx, termVars_var, List.mem_singleton,
          GLPVar.reader.injEq] at hwv
        subst hwv
        exact ⟨w, hv, hreach⟩

/-- A reader variable `v?` is live in `(gs, σ)` if it is reachable via `ReaderReach σ` from some
reader occurring in an active goal `g ∈ gs`. -/
def ReaderLive (σ : ReaderSubst L V) (gs : IdGoal L V Id) (v : V) : Prop :=
  ∃ g ∈ gs, ∃ u : V, GLPVar.reader u ∈ g.atom.vars ∧ ReaderReach σ u v

theorem readerLive_iff (σ : ReaderSubst L V) (gs : IdGoal L V Id) (v : V) :
    ReaderLive σ gs v ↔
      ∃ g ∈ gs, ∃ u : V, GLPVar.reader u ∈ g.atom.vars ∧ ReaderReach σ u v :=
  Iff.rfl

theorem readerLive_of_mem_goals {σ : ReaderSubst L V} {gs : IdGoal L V Id}
    {g : IdAtom L V Id} (hg : g ∈ gs) {v : V} (hv : GLPVar.reader v ∈ g.atom.vars) :
    ReaderLive σ gs v :=
  ⟨g, hg, v, hv, .refl v⟩

theorem readerLive_perm {σ : ReaderSubst L V} {gs₁ gs₂ : IdGoal L V Id}
    (hp : gs₁.Perm gs₂) {v : V} :
    ReaderLive σ gs₁ v ↔ ReaderLive σ gs₂ v := by
  constructor <;> rintro ⟨g, hg, u, hu, hr⟩
  · exact ⟨g, hp.subset hg, u, hu, hr⟩
  · exact ⟨g, hp.symm.subset hg, u, hu, hr⟩

theorem readerLive_step {σ : ReaderSubst L V} {gs : IdGoal L V Id}
    {x y : V} {u : L.Term (GLPVar V)}
    (hlive : ReaderLive σ gs x) (hmem : σ.map x = some u)
    (hy : GLPVar.reader y ∈ termVars u) :
    ReaderLive σ gs y := by
  rcases hlive with ⟨g, hg, v₀, hv₀, hr⟩
  exact ⟨g, hg, v₀, hv₀, hr.trans (.step hmem hy (.refl y))⟩

theorem readerLive_of_resolvesTo [DecidableEq V] {σ : ReaderSubst L V} {gs : IdGoal L V Id}
    {x y : V} {T : L.Term (GLPVar V)}
    (hlive : ReaderLive σ gs x) (hres : ResolvesTo σ (Term.var (.reader x)) T)
    (hy : GLPVar.reader y ∈ termVars T) :
    ReaderLive σ gs y := by
  obtain ⟨x', hx', hr⟩ := ReaderReach.of_resolvesTo hres hy
  simp only [termVars_var, List.mem_singleton, GLPVar.reader.injEq] at hx'
  subst hx'
  rcases hlive with ⟨g, hg, v₀, hv₀, hr₀⟩
  exact ⟨g, hg, v₀, hv₀, hr₀.trans hr⟩

/-- Every `ReaderLive` variable lies in `idGoalVars gs ++ live.flatMap (termVars ∘ snd)` for any
`AsyncCGLPResourceInv` witness `live`. -/
theorem readerLive_in_live {σ : ReaderSubst L V} {gs : IdGoal L V Id}
    {live : List (V × L.Term (GLPVar V))}
    (hlive_sub : ∀ x t, (x, t) ∈ live → σ.map x = some t)
    (hcov : ∀ x t, σ.map x = some t → x ∉ live.map Prod.fst →
      GLPVar.reader x ∉ idGoalVars gs ++ live.flatMap (fun p => termVars p.2))
    {v : V} (hlive : ReaderLive σ gs v) :
    GLPVar.reader v ∈ idGoalVars gs ++ live.flatMap (fun p => termVars p.2) := by
  rcases hlive with ⟨g, hg, u, hu, hr⟩
  have haux : ∀ {a b : V}, ReaderReach σ a b →
      GLPVar.reader a ∈ idGoalVars gs ++ live.flatMap (fun p => termVars p.2) →
      GLPVar.reader b ∈ idGoalVars gs ++ live.flatMap (fun p => termVars p.2) := by
    intro a b h
    induction h with
    | refl _ => exact id
    | @step x y z u' hmem hy _ ih =>
      intro hx_in
      have hx_live : x ∈ live.map Prod.fst := by
        by_contra hnot
        exact hcov x u' hmem hnot hx_in
      rw [List.mem_map] at hx_live
      rcases hx_live with ⟨⟨x', t'⟩, hxt', rfl⟩
      have ht_eq : t' = u' := Option.some.inj ((hlive_sub x' t' hxt').symm.trans hmem)
      subst ht_eq
      exact ih (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x', t'), hxt', hy⟩))
  exact haux hr (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨g.atom, List.mem_map.mpr ⟨g, hg, rfl⟩, hu⟩))

/-- Every variable reachable by `ResolvesTo σ` from a live term stays inside
`idGoalVars gs ++ live.flatMap (termVars ∘ snd)`, and every writer produced from a bare-reader
start lies strictly inside `live.flatMap (termVars ∘ snd)`. -/
theorem resolvesTo_vars_in_live [DecidableEq V] {σ : ReaderSubst L V} {gs : IdGoal L V Id}
    {live : List (V × L.Term (GLPVar V))}
    (hlive_sub : ∀ x t, (x, t) ∈ live → σ.map x = some t)
    (hcov : ∀ x t, σ.map x = some t → x ∉ live.map Prod.fst →
      GLPVar.reader x ∉ idGoalVars gs ++ live.flatMap (fun p => termVars p.2))
    {s T : L.Term (GLPVar V)} (hres : ResolvesTo σ s T)
    (hs_all : ∀ v ∈ termVars s, v ∈ idGoalVars gs ++ live.flatMap (fun p => termVars p.2))
    (hs_wr : ∀ w, GLPVar.writer w ∈ termVars s →
      GLPVar.writer w ∈ live.flatMap (fun p => termVars p.2)) :
    (∀ v ∈ termVars T, v ∈ idGoalVars gs ++ live.flatMap (fun p => termVars p.2)) ∧
    (∀ w, GLPVar.writer w ∈ termVars T →
      GLPVar.writer w ∈ live.flatMap (fun p => termVars p.2)) := by
  induction hres with
  | refl _ => exact ⟨hs_all, hs_wr⟩
  | @step s₁ s₂ s₃ x u hmem _ hocc hsub _ ih =>
    have hx_in_all : GLPVar.reader x ∈ idGoalVars gs ++ live.flatMap (fun p => termVars p.2) :=
      hs_all _ hocc
    have hx_live : x ∈ live.map Prod.fst := by
      by_contra hnot
      exact hcov x u hmem hnot hx_in_all
    rw [List.mem_map] at hx_live
    rcases hx_live with ⟨⟨y, u'⟩, hyu', rfl⟩
    have hu_eq : u' = u := Option.some.inj ((hlive_sub y u' hyu').symm.trans hmem)
    subst hu_eq
    apply ih
    · intro v hv
      rw [hsub, termVars_subst, List.mem_flatMap] at hv
      rcases hv with ⟨w, hw, hvw⟩
      cases w with
      | writer z =>
        simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hvw
        subst hvw; exact hs_all _ hw
      | reader z =>
        by_cases hzy : z = y
        · subst hzy
          rw [ReaderSubst.toFun_single_reader_self] at hvw
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(z, u'), hyu', hvw⟩)
        · rw [ReaderSubst.toFun_single_reader_of_ne hzy, termVars_var, List.mem_singleton] at hvw
          subst hvw; exact hs_all _ hw
    · intro w hw
      rw [hsub, termVars_subst, List.mem_flatMap] at hw
      rcases hw with ⟨v, hv, hwv⟩
      cases v with
      | writer z =>
        simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton,
          GLPVar.writer.injEq] at hwv
        subst hwv; exact hs_wr w hv
      | reader z =>
        by_cases hzy : z = y
        · subst hzy
          rw [ReaderSubst.toFun_single_reader_self] at hwv
          exact List.mem_flatMap.mpr ⟨(z, u'), hyu', hwv⟩
        · rw [ReaderSubst.toFun_single_reader_of_ne hzy, termVars_var, List.mem_singleton] at hwv
          cases hwv

/-- Backwards preservation of `ReaderLive` across an `AsyncCGLP` `Communicate` step. -/
theorem readerLive_back_of_comm [DecidableEq V] {r r' : Resolvent L V Id}
    (d : CGLPCommData r r') {y : V} (hlive : ReaderLive r'.subst r'.goals y) :
    ReaderLive r.subst r.goals y := by
  rcases hlive with ⟨g', hg', u, hu, hreach⟩
  rw [d.subst_eq] at hreach
  rw [d.goals_eq, substIdGoal_eq_map, List.mem_map] at hg'
  rcases hg' with ⟨g, hg, rfl⟩
  rw [Atom.vars_subst, List.mem_flatMap] at hu
  rcases hu with ⟨w, hw, huw⟩
  cases w with
  | writer _ => simp [ReaderSubst.toFun_writer, termVars_var] at huw
  | reader z =>
    by_cases hz : z = d.var
    · subst hz
      rw [ReaderSubst.toFun_single_reader_self] at huw
      exact ⟨g, hg, d.var, hw, .step d.mem_subst huw hreach⟩
    · rw [ReaderSubst.toFun_single_reader_of_ne hz, termVars_var, List.mem_singleton,
        GLPVar.reader.injEq] at huw
      subst huw
      exact ⟨g, hg, u, hw, hreach⟩

/-- Backwards preservation of `ReaderLive` across a proper `AsyncCGLP` `Reduce` step: any reader
not introduced by the renamed clause that is live after `Reduce` was already live before it. -/
theorem readerLive_back_of_reduce [DecidableEq V] {P : GLPProgram L V}
    {g₀ : IdGoal L V Id} {r r' : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (prev : AsyncCGLPRun P g₀ r) (d : AsyncCGLPReduceData P r r')
    (hprop : (AsyncCGLPRun.snoc prev (.reduce d)).IsProper)
    {y : V} (hlive : ReaderLive r'.subst r'.goals y)
    (hy_not_c : ∀ v ∈ (d.clause.relabel d.rename.apply).vars, v.base ≠ y) :
    ReaderLive r.subst r.goals y := by
  rcases (AsyncCGLPRun.isProper_snoc_reduce_iff prev d).mp hprop with
    ⟨hprop_prev, hapart_used, hapart_goals⟩
  obtain ⟨_, _, _, _, _, _, _, hsubst_used⟩ := asyncCGLP_resource_inv hso prev hprop_prev
  let c' := d.clause.relabel d.rename.apply
  have hgoal_mem : d.goal ∈ r.goals := List.mem_of_getElem? d.goal_mem
  have hapart_ah : VarsApart d.goal.atom.vars c'.head.vars := by
    rw [varsApart_iff]
    intro u hu w hw hEq
    exact (varsApart_iff _ _).mp hapart_goals w (List.mem_append_left _ hw) u
      (List.mem_flatMap.mpr ⟨d.goal.atom, List.mem_map.mpr ⟨d.goal, hgoal_mem, rfl⟩, hu⟩) hEq.symm
  have hstep_pres : ∀ {a b : V}, ReaderReach r'.subst a b →
      ((∃ v ∈ c'.vars, v.base = a) ∨ ReaderLive r.subst r.goals a) →
      ((∃ v ∈ c'.vars, v.base = b) ∨ ReaderLive r.subst r.goals b) := by
    intro a b hr
    induction hr with
    | refl _ => exact id
    | @step x w z rhs hmem hw _ ih =>
      intro hx
      apply ih
      rw [d.subst_eq] at hmem
      cases hr_old : r.subst.map x with
      | some rhs₀ =>
        rw [ReaderSubst.union_map_of_some hr_old, Option.some.injEq] at hmem
        subst hmem
        obtain ⟨u, hu, hub⟩ := hsubst_used x rhs₀ hr_old
        have hx_not_c : ¬ ∃ v ∈ c'.vars, v.base = x := by
          rintro ⟨v, hv, hvx⟩
          exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used v hv u hu (hvx.trans hub.symm)
        have hx_live : ReaderLive r.subst r.goals x := hx.resolve_left hx_not_c
        exact Or.inr (readerLive_step hx_live hr_old hw)
      | none =>
        rw [ReaderSubst.union_map_of_none hr_old, ReaderSubst.ofWriterSubst_map] at hmem
        have hmem_b := (d.mgu.lookup_eq_some_iff x rhs).mp hmem
        have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, rhs), hmem_b, rfl⟩
        have hw_ah := WriterSubst.mem_vars_of_unifier_rhs d.is_mgu.unifies hapart_ah hmem_b
          (WriterSubst.mem_dom_of_isWriterMGU d.is_mgu hx_dom) hw
        rcases hw_ah with hwA | hwH
        · exact Or.inr (readerLive_of_mem_goals hgoal_mem hwA)
        · exact Or.inl ⟨.reader w, List.mem_append_left _ hwH, rfl⟩
  rcases hlive with ⟨g', hg', u, hu, hr⟩
  have hu_init : (∃ v ∈ c'.vars, v.base = u) ∨ ReaderLive r.subst r.goals u := by
    rw [d.goals_eq, substIdGoal_eq_map, List.mem_map] at hg'
    rcases hg' with ⟨ga, hga, rfl⟩
    rw [Atom.vars_subst, List.mem_flatMap] at hu
    rcases hu with ⟨w, hw, huw⟩
    have hga_src : ga ∈ r.goals ∨ ga.atom ∈ c'.body := by
      rw [List.mem_append] at hga
      rcases hga with h1 | h2
      · left
        exact (listRemoveAt_perm d.goal_mem).subset (List.mem_cons_of_mem _ h1)
      · right
        have hzip : ∀ (ids : List Id) (bs : Goal L (GLPVar V)) (x : IdAtom L V Id),
            x ∈ ids.zipWith IdAtom.mk bs → x.atom ∈ bs := by
          intro ids
          induction ids with
          | nil => intro bs x hx; cases bs <;> simp at hx
          | cons i tl iht =>
            intro bs x hx
            cases bs with
            | nil => simp at hx
            | cons b bs' =>
              simp only [List.zipWith_cons_cons, List.mem_cons] at hx
              rcases hx with rfl | htl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (iht bs' x htl)
        exact hzip _ _ ga h2
    cases w with
    | reader r0 =>
      simp only [WriterSubst.toFun_reader, termVars_var, List.mem_singleton,
        GLPVar.reader.injEq] at huw
      subst huw
      rcases hga_src with hrg | hcb
      · exact Or.inr (readerLive_of_mem_goals hrg hw)
      · exact Or.inl ⟨.reader u, List.mem_append_right _ (List.mem_flatMap.mpr ⟨ga.atom, hcb, hw⟩),
          rfl⟩
    | writer x0 =>
      cases hl : d.mgu.lookup x0 with
      | none =>
        rw [WriterSubst.toFun_writer_of_not_mem ((d.mgu.lookup_eq_none_iff x0).mp hl),
          termVars_var, List.mem_singleton] at huw
        cases huw
      | some t0 =>
        have hmem_b := (d.mgu.lookup_eq_some_iff x0 t0).mp hl
        rw [WriterSubst.toFun_writer_of_mem hmem_b] at huw
        have hx0_dom : x0 ∈ d.mgu.dom := List.mem_map.mpr ⟨(x0, t0), hmem_b, rfl⟩
        have hu_ah := WriterSubst.mem_vars_of_unifier_rhs d.is_mgu.unifies hapart_ah hmem_b
          (WriterSubst.mem_dom_of_isWriterMGU d.is_mgu hx0_dom) huw
        rcases hu_ah with huA | huH
        · exact Or.inr (readerLive_of_mem_goals hgoal_mem huA)
        · exact Or.inl ⟨.reader u, List.mem_append_left _ huH, rfl⟩
  exact (hstep_pres hr hu_init).resolve_left (by rintro ⟨v, hv, hvy⟩; exact hy_not_c v hv hvy)

end UnifierAndLiveHelpers

section PermHelpers

/-- Replacing one element at `i` in `l₁` and its match at `j` in `l₂` preserves `Perm`. -/
theorem perm_set_of_getElem? {α : Type*} {l₁ l₂ : List α} {a b : α} {i j : ℕ}
    (hp : l₁.Perm l₂) (hi : l₁[i]? = some a) (hj : l₂[j]? = some a) :
    (l₁.set i b).Perm (l₂.set j b) := by
  have hset_perm : ∀ {l : List α} {k : ℕ} {x y : α}, l[k]? = some x →
      (y :: listRemoveAt l k).Perm (l.set k y) := by
    intro l k
    induction l generalizing k with
    | nil => intro _ _ hk; simp at hk
    | cons hd tl ih =>
      intro x y hk
      cases k with
      | zero => exact List.Perm.refl _
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        simp only [listRemoveAt_succ, List.set_cons_succ]
        exact (List.Perm.swap hd y _).trans (List.Perm.cons hd (ih hk))
  have hrem : (listRemoveAt l₁ i).Perm (listRemoveAt l₂ j) :=
    ((listRemoveAt_perm hi).trans (hp.trans (listRemoveAt_perm hj).symm)).cons_inv
  exact (hset_perm hi).symm.trans ((List.Perm.cons b hrem).trans (hset_perm hj))

/-- Splitting `(List.finRange n).flatMap f` at a distinguished index `i : Fin n`. -/
theorem perm_flatMap_finRange_split {α : Type*} {n : ℕ} (i : Fin n) (f : Fin n → List α) :
    ((List.finRange n).flatMap f).Perm
      (f i ++ (List.finRange n).flatMap (fun k => if k = i then [] else f k)) := by
  have hmem : i ∈ List.finRange n := List.mem_finRange i
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
  have hnd := List.nodup_finRange n
  rw [hsplit] at hnd ⊢
  have hnot₁ : i ∉ l₁ := fun hm =>
    (List.nodup_append.mp hnd).2.2 i hm i (List.mem_cons_self ..) rfl
  have hnot₂ : i ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hrest : ∀ l : List (Fin n), i ∉ l →
      l.flatMap (fun k => if k = i then [] else f k) = l.flatMap f := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a tl iht =>
      rw [List.mem_cons, not_or] at hl
      simp [List.flatMap_cons, Ne.symm hl.1, iht hl.2]
  simp only [List.flatMap_append, List.flatMap_cons, ↓reduceIte, List.nil_append,
    hrest l₁ hnot₁, hrest l₂ hnot₂]
  have h1 : (l₁.flatMap f ++ (f i ++ l₂.flatMap f)).Perm
      ((f i ++ l₁.flatMap f) ++ l₂.flatMap f) := by
    rw [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  simpa only [List.append_assoc] using h1

end PermHelpers

section MaGLPRunDef

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {Id : Type z}

/-- A single witnessed maGLP transition (Reduce, Communicate, or Cold-call) between configurations
over finite agent group `P` and GLP program `M` (Definition 3.5, `definition:maGLP`). -/
inductive MaGLPRunStep [DecidableEq Ag] [DecidableEq V]
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (P : Finset Ag)
    (c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)) : Type (max u v w z)
  | reduce (p : P) (s' : MaGLPLocalState Ag AppFn AppRel V Id)
      (d : MaGLPReduceStep M p.1 (c p) s')
      (hc' : c' = Function.update c p s')
  | comm (p q : P) (sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id)
      (d : MaGLPCommStep p.1 q.1 (c p) (c q) sp' sq')
      (heq_self : p = q → sp' = sq')
      (hc' : c' = if p = q then Function.update c p sp'
        else Function.update (Function.update c p sp') q sq')
  | coldcall (p q : P) (sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id)
      (d : MaGLPColdCallStep p.1 q.1 (c p) (c q) sp' sq')
      (hc' : c' = Function.update (Function.update c p sp') q sq')

/-- Every `MaGLPRunStep` witnesses a transition in `maGLPTransactions M P` (Definition 3.5). -/
theorem MaGLPRunStep.toTransaction [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {P : Finset Ag} {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (step : MaGLPRunStep M P c c') :
    ∃ (t : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id))
      (hsub : t.participants ⊆ P),
      t ∈ maGLPTransactions M P ∧ InClosure t hsub c c' := by
  cases step with
  | reduce p s' d hc' =>
    have hne : s' ≠ c p := by
      intro hEq
      have hm : (c p).materialized = true := hEq ▸ d.mat_eq
      exact d.res_ne (by rw [hEq, materializeLocal_of_true hm])
    let t : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id) :=
      { participants := {p.1}
        nonempty := Finset.singleton_nonempty p.1
        tx := ⟨fun _ => c p, fun _ => s', fun hEq => hne (congrFun hEq ⟨p.1,
          Finset.mem_singleton_self p.1⟩).symm⟩ }
    have hsub : t.participants ⊆ P := Finset.singleton_subset_iff.mpr p.2
    refine ⟨t, hsub, Or.inl ⟨p.1, rfl, ⟨d⟩⟩, ⟨?_, ?_⟩⟩
    · intro a ha
      have hap : a = p.1 := Finset.mem_singleton.mp ha
      have hsub_eq : (⟨a, hsub ha⟩ : P) = p := Subtype.ext hap
      rw [hsub_eq, hc', Function.update_self]; exact ⟨rfl, rfl⟩
    · intro x hx
      have hxp : x ≠ p := fun h => hx (h ▸ Finset.mem_singleton_self p.1)
      rw [isStationary_iff]
      simp [hc', Function.update_of_ne hxp]
  | comm p q sp' sq' d hself hc' =>
    have hne_q : sq' ≠ c q := by
      intro hEq
      have hm : (c q).materialized = true := hEq ▸ d.mat_q_eq
      exact d.goals_q_ne (by rw [hEq, materializeLocal_of_true hm])
    have hsub_pq : ({p.1, q.1} : Finset Ag) ⊆ P := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h2
      · exact p.2
      · exact (Finset.mem_singleton.mp h2) ▸ q.2
    let t : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id) :=
      { participants := {p.1, q.1}
        nonempty := Finset.insert_nonempty p.1 {q.1}
        tx := ⟨fun x => c ⟨x.1, hsub_pq x.2⟩,
          fun x => if x.1 = p.1 then sp' else sq',
          fun hEq => by
            have hq := congrFun hEq ⟨q.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self q.1)⟩
            by_cases hpq : p = q
            · subst hpq
              have := hself rfl
              simp only [↓reduceIte, this] at hq
              exact hne_q hq.symm
            · have hqp : q.1 ≠ p.1 := fun h => hpq (Subtype.ext h.symm)
              simp only [hqp, ↓reduceIte] at hq
              exact hne_q hq.symm⟩ }
    refine ⟨t, hsub_pq, Or.inr (Or.inl ⟨p.1, q.1, rfl, ⟨?_⟩⟩), ⟨?_, ?_⟩⟩
    · by_cases hpq : p = q
      · subst hpq; simpa [t, hself rfl] using d
      · have hne : q.1 ≠ p.1 := fun h => hpq (Subtype.ext h.symm)
        simpa [t, hne] using d
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h2
      · have hsub_eq : (⟨p.1, hsub_pq ha⟩ : P) = p := rfl
        simp only [hsub_eq, t, ↓reduceIte, true_and]
        by_cases hpq : p = q
        · subst hpq; simp [hc']
        · simp [hc', hpq]
      · have haq : a = q.1 := Finset.mem_singleton.mp h2
        subst haq
        have hsub_eq : (⟨q.1, hsub_pq ha⟩ : P) = q := rfl
        simp only [hsub_eq, t, true_and]
        by_cases hpq : p = q
        · subst hpq; simp [hc', hself rfl]
        · have hqp : q.1 ≠ p.1 := fun h => hpq (Subtype.ext h.symm)
          simp [hc', hpq, hqp]
    · intro x hx
      have hxp : x ≠ p := fun h => hx (h ▸ Finset.mem_insert_self p.1 {q.1})
      have hxq : x ≠ q := fun h =>
        hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.1))
      by_cases hpq : p = q
      · subst hpq; rw [isStationary_iff]; simp [hc', Function.update_of_ne hxp]
      · rw [isStationary_iff]
        simp [hc', hpq, Function.update_of_ne hxq, Function.update_of_ne hxp]
  | coldcall p q sp' sq' d hc' =>
    have hpq : p ≠ q := fun h => d.ne (congrArg Subtype.val h)
    have hne_q : sq' ≠ c q := by
      intro hEq
      have hm : (c q).materialized = true := hEq ▸ d.mat_q_eq
      have hmat : materializeLocal q.1 (c q) = c q := materializeLocal_of_true hm
      have hne := d.nextIn_ne
      rw [hmat] at hne
      exact hne (d.netIn_q_eq.symm.trans (congrArg MaGLPLocalState.netInVar hEq))
    have hsub_pq : ({p.1, q.1} : Finset Ag) ⊆ P := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h2
      · exact p.2
      · exact (Finset.mem_singleton.mp h2) ▸ q.2
    let t : TaggedTransaction Ag (MaGLPLocalState Ag AppFn AppRel V Id) :=
      { participants := {p.1, q.1}
        nonempty := Finset.insert_nonempty p.1 {q.1}
        tx := ⟨fun x => c ⟨x.1, hsub_pq x.2⟩,
          fun x => if x.1 = p.1 then sp' else sq',
          fun hEq => by
            have hq := congrFun hEq ⟨q.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self q.1)⟩
            have hqp : q.1 ≠ p.1 := d.ne.symm
            simp only [hqp, ↓reduceIte] at hq
            exact hne_q hq.symm⟩ }
    refine ⟨t, hsub_pq, Or.inr (Or.inr (Or.inl ⟨p.1, q.1, rfl, ⟨?_⟩⟩)), ⟨?_, ?_⟩⟩
    · have hne : q.1 ≠ p.1 := d.ne.symm
      simpa [t, hne] using d
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h2
      · simp [t, hc', Function.update_of_ne hpq, Function.update_self]
      · have haq : a = q.1 := Finset.mem_singleton.mp h2
        subst haq
        have hqp : q.1 ≠ p.1 := d.ne.symm
        simp [t, hqp, hc', Function.update_self]
    · intro x hx
      have hxp : x ≠ p := fun h => hx (h ▸ Finset.mem_insert_self p.1 {q.1})
      have hxq : x ≠ q := fun h =>
        hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.1))
      rw [isStationary_iff]
      simp [hc', Function.update_of_ne hxq, Function.update_of_ne hxp]

/-- A finite maGLP run over finite agent group `P`, GLP program `M`, and initial configuration
`init` (Definition 3.5 & Definition 3.7). -/
inductive MaGLPRun [DecidableEq Ag] [DecidableEq V]
    (M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (P : Finset Ag)
    (init : Config P (MaGLPLocalState Ag AppFn AppRel V Id)) :
    Config P (MaGLPLocalState Ag AppFn AppRel V Id) → Type (max u v w z)
  | nil : MaGLPRun M P init init
  | snoc {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)} :
      MaGLPRun M P init c → MaGLPRunStep M P c c' → MaGLPRun M P init c'

/-- Initial SO and channel-pairing hypothesis for an maGLP initial configuration `init` over `P`
(Propositions 3.6 & 3.8): every agent's materialized initial resolvent has empty substitution,
satisfies SO, owns all of its variables (including its network stream endpoints), and keeps its
initial `network` channel endpoints paired with `network` (`netOut` not occurring as reader in
agent goals, `netIn` not occurring as writer in agent goals, `netOut ≠ netIn`). -/
structure MaGLPInitSO {P : Finset Ag}
    (init : Config P (MaGLPLocalState Ag AppFn AppRel V Id)) : Prop where
  /-- Each agent starts with empty reader substitution. -/
  subst_empty : ∀ p : P, (materializeLocal p.1 (init p)).res.subst = ReaderSubst.empty
  /-- Each agent's materialized initial goal satisfies SO. -/
  goal_so : ∀ p : P, GoalSatisfiesSO (idGoalToGoal (materializeLocal p.1 (init p)).res.goals)
  /-- All variables in each agent's materialized initial goal are owned by that agent. -/
  goal_owned : ∀ p : P, ∀ v ∈ idGoalVars (materializeLocal p.1 (init p)).res.goals,
    v.base.owner = some p.1
  /-- Network stream endpoints of agent `p` are owned by `p`. -/
  netOut_owned : ∀ p : P, (materializeLocal p.1 (init p)).netOutVar.owner = some p.1
  netIn_owned : ∀ p : P, (materializeLocal p.1 (init p)).netInVar.owner = some p.1
  /-- `netOutVar` and `netInVar` are distinct base variables. -/
  net_ne : ∀ p : P,
    (materializeLocal p.1 (init p)).netOutVar ≠ (materializeLocal p.1 (init p)).netInVar
  /-- `network` holds `netOutVar?` as reader and `netInVar` as writer, so neither polarity
  reoccurs inside agent `p`'s own initial goals. -/
  netOut_not_reader : ∀ p : P,
    GLPVar.reader (materializeLocal p.1 (init p)).netOutVar ∉
      idGoalVars (materializeLocal p.1 (init p)).res.goals
  netIn_not_writer : ∀ p : P,
    GLPVar.writer (materializeLocal p.1 (init p)).netInVar ∉
      idGoalVars (materializeLocal p.1 (init p)).res.goals

/-- The canonical uniform maGLP initial configuration `p ↦ maGLPInitLocal initId`
(Definition 3.5). -/
@[expose] def maGLPInitConfig (initId : Id) (P : Finset Ag) :
    Config P (MaGLPLocalState Ag AppFn AppRel V Id) :=
  fun _ => maGLPInitLocal initId

/-- The canonical maGLP initial configuration satisfies `MaGLPInitSO`. -/
theorem maGLPInitConfig_so (initId : Id) (P : Finset Ag) :
    MaGLPInitSO (Ag := Ag) (AppFn := AppFn) (AppRel := AppRel) (V := V)
      (maGLPInitConfig initId P) where
  subst_empty := fun p => by simp [maGLPInitConfig, materializeLocal_init]
  goal_so := fun p => by
    rw [goalSatisfiesSO_iff]
    simp [maGLPInitConfig, materializeLocal_init, atomVars_mgAgent, termVars_mgCh, termVars_var]
  goal_owned := fun p v hv => by
    simp only [maGLPInitConfig, materializeLocal_init, idGoalVars_cons, idGoalVars_nil,
      List.append_nil, atomVars_mgAgent, termVars_mgCh, termVars_var, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rfl
  netOut_owned := fun p => by simp [maGLPInitConfig, materializeLocal_init]
  netIn_owned := fun p => by simp [maGLPInitConfig, materializeLocal_init]
  net_ne := fun p => by simp [maGLPInitConfig, materializeLocal_init]
  netOut_not_reader := fun p => by
    simp [maGLPInitConfig, materializeLocal_init, atomVars_mgAgent, termVars_mgCh, termVars_var]
  netIn_not_writer := fun p => by
    simp [maGLPInitConfig, materializeLocal_init, atomVars_mgAgent, termVars_mgCh, termVars_var]

namespace MaGLPRun

variable [DecidableEq Ag] [DecidableEq V]
variable {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
variable {P : Finset Ag} {init : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}

/-- Number of steps in a finite maGLP run. -/
@[expose] def length :
    {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)} → MaGLPRun M P init c → ℕ
  | _, nil => 0
  | _, snoc prev _ => prev.length + 1

/-- Configuration at step `i ≤ run.length`. -/
@[expose] def configAt :
    {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)} →
    (run : MaGLPRun M P init c) → (i : ℕ) → i ≤ run.length →
    Config P (MaGLPLocalState Ag AppFn AppRel V Id)
  | _, nil, _, _ => init
  | c', snoc prev _, i, _ =>
    if h : i ≤ prev.length then prev.configAt i h else c'

theorem configAt_last {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (run : MaGLPRun M P init c) : run.configAt run.length (le_refl _) = c := by
  cases run with
  | nil => rfl
  | snoc prev _ => simp only [length, configAt, Nat.not_succ_le_self, ↓reduceDIte]

@[simp] theorem configAt_nil (i : ℕ) (hi : i ≤ (nil (M := M) (P := P) (init := init)).length) :
    (nil (M := M) (P := P) (init := init)).configAt i hi = init := rfl

theorem configAt_snoc_of_le {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (prev : MaGLPRun M P init c) (st : MaGLPRunStep M P c c') {i : ℕ}
    (hle : i ≤ prev.length) (hi : i ≤ (snoc prev st).length) :
    (snoc prev st).configAt i hi = prev.configAt i hle := by
  simp [configAt, hle]

theorem configAt_snoc_of_gt {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (prev : MaGLPRun M P init c) (st : MaGLPRunStep M P c c') {i : ℕ}
    (hgt : ¬ i ≤ prev.length) (hi : i ≤ (snoc prev st).length) :
    (snoc prev st).configAt i hi = c' := by
  simp [configAt, hgt]

/-- All variables previously used by agent `p` along `run` (initial goals + network endpoints +
clauses reduced at `p` + fresh network input tails created at `p`). -/
@[expose] def agentUsedVars :
    {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)} →
    MaGLPRun M P init c → P → List (GLPVar (AgentVar Ag V))
  | _, nil, p =>
      idGoalVars (materializeLocal p.1 (init p)).res.goals ++
        [.reader (materializeLocal p.1 (init p)).netOutVar,
         .writer (materializeLocal p.1 (init p)).netInVar]
  | _, snoc prev (.reduce q _ d _), p =>
      if p = q then
        prev.agentUsedVars p ++ (d.step.clause.relabel d.step.rename.apply).vars
      else prev.agentUsedVars p
  | _, snoc prev (.comm _ _ _ _ _ _ _), p => prev.agentUsedVars p
  | _, snoc prev (.coldcall _ q _ _ d _), p =>
      if p = q then
        prev.agentUsedVars p ++ [.writer d.nextIn, .reader d.nextIn]
      else prev.agentUsedVars p

@[simp] theorem agentUsedVars_nil (p : P) :
    (nil (M := M) (P := P) (init := init)).agentUsedVars p =
      idGoalVars (materializeLocal p.1 (init p)).res.goals ++
        [.reader (materializeLocal p.1 (init p)).netOutVar,
         .writer (materializeLocal p.1 (init p)).netInVar] := rfl

@[simp] theorem agentUsedVars_snoc_reduce {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (prev : MaGLPRun M P init c) (q : P) (s' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPReduceStep M q.1 (c q) s') (hc' : c' = Function.update c q s') (p : P) :
    (snoc prev (.reduce q s' d hc')).agentUsedVars p =
      if p = q then
        prev.agentUsedVars p ++ (d.step.clause.relabel d.step.rename.apply).vars
      else prev.agentUsedVars p := rfl

@[simp] theorem agentUsedVars_snoc_comm {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (prev : MaGLPRun M P init c) (p₁ q : P) (sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPCommStep p₁.1 q.1 (c p₁) (c q) sp' sq')
    (hself : p₁ = q → sp' = sq')
    (hc' : c' = if p₁ = q then Function.update c p₁ sp'
      else Function.update (Function.update c p₁ sp') q sq') (p : P) :
    (snoc prev (.comm p₁ q sp' sq' d hself hc')).agentUsedVars p = prev.agentUsedVars p := rfl

@[simp] theorem agentUsedVars_snoc_coldcall {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (prev : MaGLPRun M P init c) (p₁ q : P) (sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPColdCallStep p₁.1 q.1 (c p₁) (c q) sp' sq')
    (hc' : c' = Function.update (Function.update c p₁ sp') q sq') (p : P) :
    (snoc prev (.coldcall p₁ q sp' sq' d hc')).agentUsedVars p =
      if p = q then
        prev.agentUsedVars p ++ [.writer d.nextIn, .reader d.nextIn]
      else prev.agentUsedVars p := rfl

/-- **Definition 3.7 (`def:maglp-proper-run`, `main.tex:482-485`)**:
An maGLP run is **proper** iff the run at each agent `p ∈ P` is proper — every `Reduce p`
standardizes its clause apart from all variables previously used at `p`, and every `Cold-call _ q`
picks a fresh `nextIn` variable apart from all variables previously used at `q`. -/
def IsProper :
    {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)} → MaGLPRun M P init c → Prop
  | _, nil => True
  | _, snoc prev (.reduce q _ d _) =>
      prev.IsProper ∧
      VarsApart (d.step.clause.relabel d.step.rename.apply).vars (prev.agentUsedVars q)
  | _, snoc prev (.comm _ _ _ _ _ _ _) => prev.IsProper
  | _, snoc prev (.coldcall _ q _ _ d _) =>
      prev.IsProper ∧ ∀ v ∈ prev.agentUsedVars q, d.nextIn ≠ v.base

theorem isProper_nil : (MaGLPRun.nil (M := M) (P := P) (init := init)).IsProper := trivial

theorem isProper_snoc_reduce_iff {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (prev : MaGLPRun M P init c) (q : P) (s' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPReduceStep M q.1 (c q) s') (hc' : c' = Function.update c q s') :
    (MaGLPRun.snoc prev (.reduce q s' d hc')).IsProper ↔
      prev.IsProper ∧
      VarsApart (d.step.clause.relabel d.step.rename.apply).vars (prev.agentUsedVars q) :=
  Iff.rfl

theorem isProper_snoc_comm_iff {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (prev : MaGLPRun M P init c) (p q : P) (sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPCommStep p.1 q.1 (c p) (c q) sp' sq') (hself : p = q → sp' = sq')
    (hc' : c' = if p = q then Function.update c p sp'
      else Function.update (Function.update c p sp') q sq') :
    (MaGLPRun.snoc prev (.comm p q sp' sq' d hself hc')).IsProper ↔ prev.IsProper :=
  Iff.rfl

theorem isProper_snoc_coldcall_iff {c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (prev : MaGLPRun M P init c) (p q : P) (sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPColdCallStep p.1 q.1 (c p) (c q) sp' sq')
    (hc' : c' = Function.update (Function.update c p sp') q sq') :
    (MaGLPRun.snoc prev (.coldcall p q sp' sq' d hc')).IsProper ↔
      prev.IsProper ∧ ∀ v ∈ prev.agentUsedVars q, d.nextIn ≠ v.base :=
  Iff.rfl

/-- Every variable in `run.agentUsedVars p` is owned by `p`. -/
theorem agentUsedVars_owned (hinit : MaGLPInitSO init)
    {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (run : MaGLPRun M P init c) (p : P) :
    ∀ v ∈ run.agentUsedVars p, v.base.owner = some p.1 := by
  induction run with
  | nil =>
    intro v hv
    simp only [agentUsedVars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h1 | rfl | rfl
    · exact hinit.goal_owned p v h1
    · exact hinit.netOut_owned p
    · exact hinit.netIn_owned p
  | snoc prev step ih =>
    intro v hv
    cases step with
    | reduce q _ d _ =>
      by_cases hpq : p = q
      · subst hpq
        simp only [agentUsedVars, ↓reduceIte, List.mem_append] at hv
        rcases hv with h1 | h2
        · exact ih v h1
        · rw [Clause.vars_relabel, List.mem_map] at h2
          rcases h2 with ⟨w, hw, rfl⟩
          have hbase : (d.step.rename.apply w).base = d.step.rename.onBase w.base := by
            cases w <;> rfl
          rw [hbase]
          exact d.rename_owned w hw
      · simp only [agentUsedVars, hpq, ↓reduceIte] at hv
        exact ih v hv
    | comm _ _ _ _ _ _ _ => exact ih v hv
    | coldcall _ q _ _ d _ =>
      by_cases hpq : p = q
      · subst hpq
        simp only [agentUsedVars, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with h1 | rfl | rfl
        · exact ih v h1
        · exact d.nextIn_owned
        · exact d.nextIn_owned
      · simp only [agentUsedVars, hpq, ↓reduceIte] at hv
        exact ih v hv

/-- **Definition 3.7 (`def:maglp-proper-run`, `main.tex:484`)**:
The per-agent outcome tuple of an maGLP run `init →* c` under a global variable assignment
`θ : GLPVar (AgentVar Ag V) → (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))`,
associating to each agent `p : P` the pair of its erased initial goal `(G₀ p) θ /?` and erased
final goal `(Gₙ p) θ /?`. -/
@[expose] def Outcome {c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (_run : MaGLPRun M P init c)
    (θ : GLPVar (AgentVar Ag V) → (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))) :
    P → Goal (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) ×
        Goal (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) :=
  fun p =>
    (eraseReadersGoal (substGoal (idGoalToGoal (materializeLocal p.1 (init p)).res.goals) θ),
     eraseReadersGoal (substGoal (idGoalToGoal (materializeLocal p.1 (c p)).res.goals) θ))

end MaGLPRun

/-- The lifted initial goal `G₀^L` of the lifted system `L` (Proposition 3.8, `main.tex:487`):
the `network/2n` atom paired to every agent's initial network channels, followed by the lifted
initial goals of all agents `enum 0, ..., enum (n - 1)`. -/
@[expose] def liftedInitGoal {n : ℕ} {P : Finset Ag}
    (init : Config P (MaGLPLocalState Ag AppFn AppRel V Id))
    (enum : Fin n ≃ P) :
    IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
  ⟨Sum.inr 0, networkAtom
    (fun k => Term.var (.reader (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netOutVar)))
    (fun k =>
      Term.var (.writer (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netInVar)))⟩ ::
  (List.finRange n).flatMap (fun k =>
    (materializeLocal (enum k).1 (init (enum k))).res.goals.map (fun g =>
      ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) (GLPVar.map Sum.inl) g.atom⟩))

theorem liftedInitGoal_eq_cons {n : ℕ} {P : Finset Ag}
    (init : Config P (MaGLPLocalState Ag AppFn AppRel V Id)) (enum : Fin n ≃ P) :
    liftedInitGoal init enum =
      ⟨Sum.inr 0, networkAtom
        (fun k =>
          Term.var (.reader (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netOutVar)))
        (fun k =>
          Term.var (.writer (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netInVar)))⟩ ::
      (List.finRange n).flatMap (fun k =>
        (materializeLocal (enum k).1 (init (enum k))).res.goals.map (fun g =>
          ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) (GLPVar.map Sum.inl) g.atom⟩)) := rfl

/-- If `init` satisfies `MaGLPInitSO`, then the lifted initial goal `liftedInitGoal init enum`
satisfies the Single-Occurrence (SO) invariant. -/
theorem liftedInitGoal_so {n : ℕ} {P : Finset Ag}
    {init : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinit : MaGLPInitSO init) (enum : Fin n ≃ P) :
    GoalSatisfiesSO (idGoalToGoal (liftedInitGoal init enum)) := by
  rw [goalSatisfiesSO_iff]
  change (idGoalVars (liftedInitGoal init enum)).Nodup
  rw [liftedInitGoal]
  have hcons_vars : ∀ (a : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id))
      (tl : IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id)),
      idGoalVars (a :: tl) = a.atom.vars ++ idGoalVars tl := fun _ _ => rfl
  rw [hcons_vars, List.nodup_append]
  let netAtom : Atom (LiftedLang Ag AppFn AppRel n) (GLPVar (LiftedVar Ag V)) :=
    networkAtom
      (fun k =>
        Term.var (GLPVar.reader (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netOutVar)))
      (fun k =>
        Term.var (GLPVar.writer (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netInVar)))
  let agentGoals : IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    (List.finRange n).flatMap (fun k =>
      (materializeLocal (enum k).1 (init (enum k))).res.goals.map (fun g =>
        ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) (GLPVar.map Sum.inl) g.atom⟩))
  have hnet_perm : netAtom.vars.Perm
      ((List.finRange n).map (fun k =>
          GLPVar.reader (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netOutVar)) ++
       (List.finRange n).map (fun k =>
          GLPVar.writer (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netInVar))) := by
    let f : Fin (2 * n) → List (GLPVar (LiftedVar Ag V)) := fun idx =>
      termVars (netAtom.args idx)
    have hp := perm_fin2n_split f
    have heven : (List.finRange n).flatMap (fun k => f ⟨2 * k.1, by omega⟩) =
        (List.finRange n).map (fun k =>
          GLPVar.reader (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netOutVar)) := by
      have hfm : ∀ (l : List (Fin n)) (g : Fin n → GLPVar (LiftedVar Ag V)),
          l.flatMap (fun k => [g k]) = l.map g := by
        intro l g; induction l <;> simp [List.flatMap_cons, *]
      simpa [f, netAtom, networkAtom_args, networkArgs_even, termVars_var] using
        hfm (List.finRange n) _
    have hodd : (List.finRange n).flatMap (fun k => f ⟨2 * k.1 + 1, by omega⟩) =
        (List.finRange n).map (fun k =>
          GLPVar.writer (Sum.inl (materializeLocal (enum k).1 (init (enum k))).netInVar)) := by
      have hfm : ∀ (l : List (Fin n)) (g : Fin n → GLPVar (LiftedVar Ag V)),
          l.flatMap (fun k => [g k]) = l.map g := by
        intro l g; induction l <;> simp [List.flatMap_cons, *]
      simpa [f, netAtom, networkAtom_args, networkArgs_odd, termVars_var] using
        hfm (List.finRange n) _
    exact hp.trans (by rw [heven, hodd])
  have hnet_nd : netAtom.vars.Nodup := by
    rw [hnet_perm.nodup_iff, List.nodup_append]
    refine ⟨(List.nodup_finRange n).map (fun k₁ k₂ hEq => ?_),
      (List.nodup_finRange n).map (fun k₁ k₂ hEq => ?_), ?_⟩
    · simp only [GLPVar.reader.injEq, Sum.inl.injEq] at hEq
      have hown := (hinit.netOut_owned (enum k₁)).symm.trans
        ((congrArg AgentVar.owner hEq).trans (hinit.netOut_owned (enum k₂)))
      exact enum.injective (Subtype.ext (Option.some.inj hown))
    · simp only [GLPVar.writer.injEq, Sum.inl.injEq] at hEq
      have hown := (hinit.netIn_owned (enum k₁)).symm.trans
        ((congrArg AgentVar.owner hEq).trans (hinit.netIn_owned (enum k₂)))
      exact enum.injective (Subtype.ext (Option.some.inj hown))
    · intro a ha b hb hEq
      rw [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      cases hEq
  have hag_vars : idGoalVars agentGoals =
      (List.finRange n).flatMap (fun k =>
        (idGoalVars (materializeLocal (enum k).1 (init (enum k))).res.goals).map
          (GLPVar.map Sum.inl)) := by
    simp only [agentGoals, idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap,
      List.map_flatMap, List.flatMap_assoc]
    refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
    simp only [List.map_map, Function.comp_def, List.flatMap_map]
    refine congrArg (fun g => (materializeLocal (enum k).1 (init (enum k))).res.goals.flatMap g)
      (funext fun ga => liftAtomMap_vars (n := n) (GLPVar.map Sum.inl) ga.atom)
  have hag_nd : (idGoalVars agentGoals).Nodup := by
    rw [hag_vars, List.nodup_flatMap]
    refine ⟨fun k _ => ((goalSatisfiesSO_iff _).mp (hinit.goal_so (enum k))).map
      (GLPVar.map_injective Sum.inl_injective), ?_⟩
    refine (List.nodup_finRange n).pairwise_of_forall_ne (fun k₁ _ k₂ _ hne v hv₁ hv₂ => ?_)
    rw [List.mem_map] at hv₁ hv₂
    rcases hv₁ with ⟨w₁, hw₁, rfl⟩
    rcases hv₂ with ⟨w₂, hw₂, hEq⟩
    have hwEq : w₁ = w₂ := GLPVar.map_injective Sum.inl_injective hEq.symm
    subst hwEq
    have hown := (hinit.goal_owned (enum k₁) w₁ hw₁).symm.trans
      (hinit.goal_owned (enum k₂) w₁ hw₂)
    exact hne (enum.injective (Subtype.ext (Option.some.inj hown)))
  refine ⟨hnet_nd, hag_nd, ?_⟩
  intro v hv₁ w hv₂ hEq
  subst hEq
  have hv1' := hnet_perm.subset hv₁
  rw [hag_vars, List.mem_flatMap] at hv₂
  rcases hv₂ with ⟨k₂, _, hvk₂⟩
  rw [List.mem_map] at hvk₂
  rcases hvk₂ with ⟨v₀, hv₀, rfl⟩
  rw [List.mem_append, List.mem_map, List.mem_map] at hv1'
  rcases hv1' with ⟨k₁, _, hEq⟩ | ⟨k₁, _, hEq⟩
  · cases v₀ with
    | writer _ => simp at hEq
    | reader x =>
      simp only [GLPVar.map_reader, GLPVar.reader.injEq, Sum.inl.injEq] at hEq
      have hown := (hinit.netOut_owned (enum k₁)).symm.trans
        ((congrArg AgentVar.owner hEq).trans (hinit.goal_owned (enum k₂) (.reader x) hv₀))
      have hk : k₁ = k₂ := enum.injective (Subtype.ext (Option.some.inj hown))
      subst hk
      exact hinit.netOut_not_reader (enum k₁) (hEq ▸ hv₀)
  · cases v₀ with
    | reader _ => simp at hEq
    | writer x =>
      simp only [GLPVar.map_writer, GLPVar.writer.injEq, Sum.inl.injEq] at hEq
      have hown := (hinit.netIn_owned (enum k₁)).symm.trans
        ((congrArg AgentVar.owner hEq).trans (hinit.goal_owned (enum k₂) (.writer x) hv₀))
      have hk : k₁ = k₂ := enum.injective (Subtype.ext (Option.some.inj hown))
      subst hk
      exact hinit.netIn_not_writer (enum k₁) (hEq ▸ hv₀)

end MaGLPRunDef

end Papers.arxiv_2607_21189
